use crate::{
    GcRuntime, ObjRef, Value,
    gc::{BoxedObj, ObjMut},
};

#[derive(PartialEq, Eq)]
pub(crate) enum DraftSlot {
    RecordSlot(usize),
    Element(usize),
    MapValue(usize),
}

impl DraftSlot {
    fn value_mut<'a>(&self, object: ObjMut<'a>) -> Option<&'a mut Value> {
        match (self, object) {
            (Self::RecordSlot(index), ObjMut::Record { fields }) => fields.get_mut(*index),
            (Self::Element(index), ObjMut::Array(arr)) => arr.as_mut_slice().get_mut(*index),
            (Self::Element(index), ObjMut::Tuple(values) | ObjMut::TagN { values }) => {
                values.get_mut(*index)
            }
            (Self::Element(0), ObjMut::Tag1 { payload }) => Some(payload),
            (Self::Element(0), ObjMut::Tag2 { a, .. }) => Some(a),
            (Self::Element(1), ObjMut::Tag2 { b, .. }) => Some(b),
            (Self::MapValue(index), ObjMut::Map(map)) => map.value_mut(*index),
            _ => None,
        }
    }
}

pub(crate) struct DraftNode {
    pub(crate) draft: Value,
    incoming: Option<(Value, DraftSlot)>,
}

impl GcRuntime {
    pub fn draft_begin(&mut self, base: Value) -> Result<Value, &'static str> {
        let copy = self
            .copy_draft_node(base)
            .ok_or("draft needs a shared object")?;
        let draft = self.alloc_boxed(BoxedObj::Draft { copy: Some(copy) });
        self.mark_draft_root(draft, copy);
        Ok(draft)
    }

    pub fn draft_read(&self, draft: Value) -> Result<Value, &'static str> {
        match self.object(draft) {
            Some(ObjRef::Draft { copy }) => Ok(copy),
            _ => Err("invalid draft"),
        }
    }

    pub fn draft_write(&mut self, draft: Value, value: Value) -> Result<(), &'static str> {
        self.draft_read(draft)?;
        self.pin(draft);
        let copy = self.copy_draft_node(value);
        self.unpin(draft);
        let copy = copy.ok_or("draft needs a shared object")?;
        let Some(ObjMut::Draft { copy: root }) = self.object_mut(draft) else {
            return Err("invalid draft");
        };
        *root = Some(copy);
        self.write_barrier(draft, copy);
        self.mark_draft_root(draft, copy);
        Ok(())
    }

    pub fn draft_commit(&mut self, draft: Value) -> Result<Value, &'static str> {
        let copy = self.draft_read(draft)?;
        self.draft_abort(draft)?;
        Ok(copy)
    }

    pub fn draft_abort(&mut self, draft: Value) -> Result<(), &'static str> {
        match self.object_mut(draft) {
            Some(ObjMut::Draft { copy }) if copy.is_some() => {
                *copy = None;
                self.draft_nodes.retain(|_, node| node.draft != draft);
                self.sync_has_drafts();
                Ok(())
            }
            _ => Err("invalid draft"),
        }
    }

    pub(crate) fn draft_child(
        &mut self,
        parent: Value,
        slot: DraftSlot,
        child: Value,
    ) -> Option<Value> {
        let Some(draft) = self.draft_nodes.get(&parent).map(|node| node.draft) else {
            return Some(child);
        };
        if self.draft_nodes.get(&child).is_some_and(|node| {
            node.draft == draft
                && node
                    .incoming
                    .as_ref()
                    .is_some_and(|(source, key)| *source == parent && *key == slot)
        }) {
            return Some(child);
        }
        // Each inspected edge gets its own shallow copy. Even through a cycle,
        // the remainder of the path can still share the original snapshot.
        self.pin(draft);
        self.pin(parent);
        let copy = self.copy_draft_node(child);
        self.unpin(parent);
        self.unpin(draft);
        let Some(copy) = copy else {
            return Some(child);
        };
        *slot.value_mut(self.object_mut(parent)?)? = copy;
        self.write_barrier(parent, copy);
        self.draft_nodes.insert(
            copy,
            DraftNode {
                draft,
                incoming: Some((parent, slot)),
            },
        );
        self.sync_has_drafts();
        Some(copy)
    }

    pub(crate) fn draft_insertion(
        &mut self,
        target: Value,
        value: Value,
    ) -> Result<Value, &'static str> {
        if self.draft_nodes.contains_key(&target) && self.draft_nodes.contains_key(&value) {
            // A live working draft value used as data must retain the contents
            // it had at insertion, even if its source path is edited later.
            self.clone_graph(value)
        } else {
            Ok(value)
        }
    }

    fn mark_draft_root(&mut self, draft: Value, copy: Value) {
        self.draft_nodes.insert(
            copy,
            DraftNode {
                draft,
                incoming: None,
            },
        );
        self.sync_has_drafts();
    }

    fn copy_draft_node(&mut self, value: Value) -> Option<Value> {
        if value.unit_tag_id().is_some() {
            return Some(value);
        }
        self.shallow_clone_node(value)
    }
}
