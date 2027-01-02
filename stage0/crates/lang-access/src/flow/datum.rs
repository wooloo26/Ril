use super::*;

impl Datum {
    pub(crate) fn source(span: Span, mode: Access, new: bool) -> Self {
        Self::from_inner(DatumInner {
            roots: vec![Origin {
                region: if new {
                    Region::allocation(span)
                } else {
                    Region::root(span)
                },
                mode,
                inherits_mode: false,
                callback_result: None,
                storage_read: None,
                array_extent: None,
                snapshot_provider: None,
                function_instance: None,
                clone_member: false,
                detached_snapshot: false,
                detached_member: false,
                return_allocation: None,
                reception: Vec::new(),
                new,
                trivially_fresh: false,
                opaque_new: false,
                explicit_share: false,
                from_variable: false,
                call_scoped_access: false,
                entry_graph: None,
                capture: None,
                dependencies: BTreeSet::new(),
                anchor_scopes: BTreeSet::new(),
                branches: BTreeMap::new(),
                variant: None,
                draft: None,
                alloc_region: AllocRegion::StaticOrGc,
            }],
            requires_new: new,
            ..DatumInner::default()
        })
    }

    pub(crate) fn source_in(span: Span, mode: Access, new: bool, region: AllocRegion) -> Self {
        let mut datum = Self::source(span, mode, new);
        for root in &mut datum.roots {
            root.alloc_region = region;
        }
        datum
    }

    pub(crate) fn immutable_alloc(span: Span, region: AllocRegion) -> Self {
        let mut datum = Self::source_in(span, Access::Immutable, false, region);
        for root in &mut datum.roots {
            root.region = Region::allocation(span);
        }
        datum
    }

    pub(crate) fn opaque_new(span: Span) -> Self {
        let mut datum = Self::source(span, Access::Mut, true);
        for root in &mut datum.roots {
            root.opaque_new = true;
        }
        datum
    }

    pub(crate) fn origins(&self) -> Box<dyn Iterator<Item = &Origin> + '_> {
        Box::new(
            self.roots
                .iter()
                .chain(self.members.values().flat_map(Self::origins)),
        )
    }

    pub(crate) fn enter_capture(
        &mut self,
        callable: Span,
        binding: Span,
        mode: Mode,
        inferred: bool,
        sources: &BTreeSet<Span>,
    ) {
        for root in &mut self.roots {
            if sources.contains(&root.region.source) {
                root.capture = Some(CaptureEntry {
                    callable,
                    binding,
                    inferred,
                    shared: mode == Mode::Shared,
                });
            }
        }
        for member in self.members.values_mut() {
            member.transform(&mut |origin| {
                if sources.contains(&origin.region.source) {
                    origin.capture = Some(CaptureEntry {
                        callable,
                        binding,
                        inferred,
                        shared: origin.mode == Access::Shared,
                    });
                }
            });
        }
    }

    pub(super) fn call_participants(&self, mode: Mode) -> impl Iterator<Item = (&Origin, Mode)> {
        self.roots.iter().map(move |origin| (origin, mode)).chain(
            self.members
                .values()
                .flat_map(Self::origins)
                .map(move |origin| {
                    let mode = if matches!(mode, Mode::Mut | Mode::New | Mode::Via)
                        && origin.mode == Access::Shared
                    {
                        Mode::Shared
                    } else {
                        mode
                    };
                    (origin, mode)
                }),
        )
    }

    pub(crate) fn visit_origins(
        &self,
        path: &mut Vec<Coordinate>,
        visit: &mut impl FnMut(&[Coordinate], &Origin),
    ) {
        self.visit_nodes(path, &mut |path, node| {
            for origin in &node.roots {
                visit(path, origin);
            }
        });
    }

    pub(crate) fn visit_nodes(
        &self,
        path: &mut Vec<Coordinate>,
        visit: &mut impl FnMut(&[Coordinate], &Self),
    ) {
        visit(path, self);
        for (coordinate, member) in &self.members {
            path.push(coordinate.clone());
            member.visit_nodes(path, visit);
            path.pop();
        }
    }

    pub(crate) fn transform(&mut self, f: &mut impl FnMut(&mut Origin)) {
        self.roots.iter_mut().for_each(&mut *f);
        for member in self.members.values_mut() {
            member.transform(f);
        }
    }

    pub(crate) fn retain_compatible_origins(&mut self, choices: &Choices) {
        self.roots
            .retain(|root| compatible(&root.branches, choices));
        for member in self.members.values_mut() {
            member.retain_compatible_origins(choices);
        }
    }

    pub(crate) fn set_trivially_fresh(&mut self, value: bool) {
        self.trivially_fresh = value;
        for root in &mut self.roots {
            root.trivially_fresh = value;
        }
    }

    pub(crate) fn promote_trivially_fresh(&mut self) {
        if !self.trivially_fresh {
            return;
        }
        self.trivially_fresh = false;
        self.requires_new = true;
        for root in &mut self.roots {
            root.fix_mode(Access::Mut);
            root.new = true;
            root.trivially_fresh = false;
        }
        for member in self.members.values_mut() {
            member.promote_trivially_fresh();
        }
    }

    pub(crate) fn joined(mut self, mut other: Self) -> Self {
        if self.ptr_eq(&other) {
            return self;
        }
        let self_empty = self.roots.is_empty() && self.members.is_empty();
        let other_empty = other.roots.is_empty() && other.members.is_empty();
        if self.trivially_fresh && other.requires_new {
            self.promote_trivially_fresh();
        } else if other.trivially_fresh && self.requires_new {
            other.promote_trivially_fresh();
        }
        if self.requires_new
            && !other.requires_new
            && !other.roots.is_empty()
            && other.roots.iter().all(|r| r.mode == Access::Immutable)
            && self.accepts_snapshot_sources(&mut |_| false)
        {
            self.freeze();
        } else if other.requires_new
            && !self.requires_new
            && !self.roots.is_empty()
            && self.roots.iter().all(|r| r.mode == Access::Immutable)
            && other.accepts_snapshot_sources(&mut |_| false)
        {
            other.freeze();
        }
        self.materialize_range_alternatives(&other);
        other.materialize_range_alternatives(&self);
        let mut other = other.into_inner();
        let this = self.inner_mut();
        if this.roots.is_empty() {
            this.capture_paths = other.capture_paths;
        } else if !other.roots.is_empty() {
            for (path, definite) in &mut this.capture_paths {
                *definite &= other.capture_paths.remove(path).unwrap_or(false);
            }
            this.capture_paths
                .extend(other.capture_paths.into_keys().map(|path| (path, false)));
        }
        this.roots.append(&mut other.roots);
        this.roots.sort_unstable();
        this.roots.dedup();
        // Widen branch correlations before fact growth makes nested branches impractical.
        if this.roots.len() > BRANCH_LIMIT {
            for root in &mut this.roots {
                root.branches.clear();
            }
            this.roots.sort_unstable();
            this.roots.dedup();
        } else if this.roots.iter().any(|root| root.branches.is_empty())
            && this.roots.iter().any(|root| !root.branches.is_empty())
        {
            // An unbranched origin subsumes identical branch-tagged origins,
            // keeping widening monotone across loop fixpoint iterations.
            let unbranched: BTreeSet<Origin> = this
                .roots
                .iter()
                .filter(|root| root.branches.is_empty())
                .cloned()
                .collect();
            this.roots.retain(|root| {
                if root.branches.is_empty() {
                    return true;
                }
                let mut probe = root.clone();
                probe.branches.clear();
                !unbranched.contains(&probe)
            });
        }
        for (coordinate, value) in other.members {
            match this.members.entry(coordinate) {
                std::collections::btree_map::Entry::Occupied(mut entry) => {
                    let prev = std::mem::take(entry.get_mut());
                    *entry.get_mut() = prev.joined(value);
                }
                std::collections::btree_map::Entry::Vacant(entry) => {
                    entry.insert(value);
                }
            }
        }
        this.results.append(&mut other.results);
        this.linear.append(&mut other.linear);
        if this.array_len != other.array_len {
            this.array_len = None;
        }
        if this.map_keys != other.map_keys {
            this.map_keys = None;
        }
        this.requires_new = match (self_empty, other_empty) {
            (true, false) => other.requires_new,
            (false, true) => this.requires_new,
            _ => this.requires_new && other.requires_new,
        };
        this.trivially_fresh = match (self_empty, other_empty) {
            (true, false) => other.trivially_fresh,
            (false, true) => this.trivially_fresh,
            _ => this.trivially_fresh && other.trivially_fresh,
        };
        this.latent_effects.append(&mut other.latent_effects);
        this.latent_operations.append(&mut other.latent_operations);
        this.latent_effect_vars
            .append(&mut other.latent_effect_vars);
        this.latent_direct_effect_vars
            .append(&mut other.latent_direct_effect_vars);
        this.latent_open_effect |= other.latent_open_effect;
        this.latent_direct_open_effect |= other.latent_direct_open_effect;
        this.environments.append(&mut other.environments);
        for (owner, existing_storage) in other.publications {
            *this.publications.entry(owner).or_default() |= existing_storage;
        }
        for (owner, sources) in other.invocations {
            let captures = this.invocations.entry(owner).or_default();
            for (source, targets) in sources {
                captures.entry(source).or_default().extend(targets);
            }
        }
        this.live_callable_state |= other.live_callable_state;
        this.uses_ctl_handler |= other.uses_ctl_handler;
        this.result_fresh &= other.result_fresh;
        this.token_region = match (this.token_region, other.token_region) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        };
        self
    }

    pub(super) fn materialize_range_alternatives(&mut self, other: &Self) {
        if !self.members.keys().any(Coordinate::is_range) {
            return;
        }
        for coordinate in other.members.keys() {
            if matches!(coordinate, Coordinate::Index(_))
                && !self.members.contains_key(coordinate)
                && let Some(member) = self.known_member(coordinate)
            {
                self.members.insert(coordinate.clone(), member);
            }
        }
    }

    pub(crate) fn project(&self, coordinate: Coordinate, mode: Access) -> Self {
        let mut value = self.project_schema(coordinate, mode.as_mode());
        value.receive_cloned_member(mode.as_mode());
        value
    }

    pub(super) fn project_schema(&self, coordinate: Coordinate, mode: Mode) -> Self {
        if let Some(mut member) = self.known_member(&coordinate) {
            self.project_capture_paths(&coordinate, &mut member, false);
            self.project_storage_read(&coordinate, &mut member);
            self.project_known(&mut member, &coordinate, mode);
            return member;
        }
        self.project_opaque(coordinate, mode)
    }

    pub(super) fn project_known(&self, member: &mut Self, coordinate: &Coordinate, mode: Mode) {
        if !self.roots.is_empty() && self.roots.iter().all(|root| root.draft.is_some()) {
            // Access is to the draft path. The stored value may have come
            // from an immutable source that the update does not mutate.
            let path = self.project_opaque(coordinate.clone(), mode).into_inner();
            member.roots = path.roots;
            member.requires_new = path.requires_new;
        } else {
            self.attenuate(member);
        }
    }

    pub(super) fn receive_cloned_member(&mut self, mode: Mode) {
        for root in &mut self.roots {
            if std::mem::take(&mut root.clone_member) {
                root.project_mode(mode);
                if matches!(mode, Mode::Ref | Mode::Shared | Mode::Via) {
                    root.new = false;
                }
            }
        }
    }

    pub(crate) fn known_member(&self, coordinate: &Coordinate) -> Option<Self> {
        if coordinate.is_range() {
            self.members
                .iter()
                .filter(|(key, _)| {
                    coordinate.covers(key) || key.is_range() && key.covers(coordinate)
                })
                .map(|(_, value)| value.clone())
                .reduce(Self::joined)
        } else if let Some(value) = self.members.get(coordinate) {
            Some(value.clone())
        } else {
            let detached = self.roots.iter().any(|root| root.detached_snapshot);
            self.members
                .iter()
                .filter(|(key, _)| {
                    (matches!(coordinate, Coordinate::Index(_)) || detached)
                        && key.is_range()
                        && key.covers(coordinate)
                })
                .map(|(_, member)| member.clone())
                .reduce(Self::joined)
        }
    }

    pub(super) fn project_opaque(&self, coordinate: Coordinate, mode: Mode) -> Self {
        let roots: Vec<_> = self
            .roots
            .iter()
            .map(|origin| {
                let mut origin = origin.clone();
                origin.region.selection.push(coordinate.clone());
                if let Some(read) = &mut origin.storage_read {
                    read.path.push(coordinate.clone());
                }
                origin.array_extent = None;
                origin.snapshot_provider = None;
                origin.function_instance = None;
                origin.variant = None;
                origin.from_variable = false;
                if origin.draft.is_none() {
                    origin.project_mode(mode);
                    // The schema of an opaque member selection can expose authority
                    // which survived the transfer of its enclosing new object.
                    // Similarly, an opaque `-> new` return may contain existing immutable
                    // values in plain members, so projecting a `Mode::Plain` member cannot
                    // treat the child as freshly allocated `new`.
                    if mode == Mode::Plain && origin.opaque_new {
                        origin.mode = Access::Immutable;
                        origin.new = false;
                        origin.opaque_new = false;
                    } else if matches!(mode, Mode::Ref | Mode::Shared | Mode::Via) {
                        origin.new = false;
                        origin.opaque_new = false;
                    }
                }
                origin
            })
            .collect();
        let mut member = Self::from_inner(DatumInner {
            requires_new: self.requires_new && roots.iter().all(|root| root.new),
            trivially_fresh: self.trivially_fresh && !self.requires_new,
            roots,
            ..DatumInner::default()
        });
        self.project_capture_paths(&coordinate, &mut member, false);
        member
    }

    pub(super) fn attenuate(&self, member: &mut Self) {
        member.requires_new &= self.requires_new;
        for root in &mut member.roots {
            root.from_variable = false;
            root.anchor_scopes
                .extend(self.roots.iter().flat_map(|parent| &parent.anchor_scopes));
        }
        if self.roots.iter().all(|root| !root.mode.writes()) {
            if self.roots.iter().all(|root| root.mode == Access::Immutable) {
                let keep_trivially_fresh = self.trivially_fresh && member.trivially_fresh;
                member.freeze();
                member.trivially_fresh = keep_trivially_fresh;
            } else {
                member.transform(&mut |origin| {
                    if origin.inherits_mode || !origin.reception.is_empty() {
                        origin.project_mode(Mode::Ref);
                        origin.explicit_share = false;
                        if let Some(result) = &mut origin.callback_result {
                            result.cap = Some(Access::Ref.project(origin.mode));
                        }
                    } else {
                        origin.fix_mode(Access::Ref.project(origin.mode));
                    }
                    origin.new = false;
                });
                member.requires_new = false;
                member.trivially_fresh = false;
            }
        }
    }

    pub(crate) fn slot_projection(&self, coordinate: Coordinate) -> Self {
        let mut roots = self.roots.clone();
        for root in &mut roots {
            // An observation selects the parent object. This coordinate
            // addresses a slot within that object.
            root.region.selection.push(coordinate.clone());
        }
        let mut slot = Self::from_inner(DatumInner {
            roots,
            ..DatumInner::default()
        });
        self.project_capture_paths(&coordinate, &mut slot, false);
        slot
    }

    pub(crate) fn transparent_payload_projection(&self, coordinate: Coordinate) -> Self {
        let mut roots = self.roots.clone();
        for root in &mut roots {
            root.region.selection.push(coordinate.clone());
            root.snapshot_provider = None;
            root.function_instance = None;
            root.variant = None;
            root.from_variable = false;
        }
        let mut member = Self::from_inner(DatumInner {
            requires_new: self.requires_new,
            trivially_fresh: self.trivially_fresh,
            roots,
            ..DatumInner::default()
        });
        self.project_capture_paths(&coordinate, &mut member, false);
        member
    }

    pub(super) fn project_capture_paths(
        &self,
        coordinate: &Coordinate,
        member: &mut Self,
        stored: bool,
    ) {
        for (path, &definite) in &self.capture_paths {
            if !stored || !member.publications.contains_key(&path.owner) {
                let mut path = path.clone();
                path.region.selection.push(coordinate.clone());
                *member.capture_paths.entry(path).or_default() |= definite;
            }
        }
    }

    pub(super) fn project_storage_read(&self, coordinate: &Coordinate, member: &mut Self) {
        if let Some(read) = self
            .roots
            .first()
            .and_then(|root| root.storage_read.as_ref())
            && self
                .roots
                .iter()
                .all(|root| root.storage_read.as_ref() == Some(read))
        {
            let mut read = read.clone();
            read.path.push(coordinate.clone());
            for root in &mut member.roots {
                root.storage_read = Some(read.clone());
            }
        }
    }

    pub(crate) fn creates_environment(&self) -> bool {
        !self.environments.is_empty() || self.members.values().any(Self::creates_environment)
    }

    pub(crate) fn contains_live_callable_environment(&self) -> bool {
        self.live_callable_state
            || !self.environments.is_empty()
                && self
                    .members
                    .values()
                    .flat_map(Self::origins)
                    .any(|origin| origin.mode != Access::Immutable)
            || self
                .members
                .values()
                .any(Self::contains_live_callable_environment)
    }

    pub(crate) fn cloned_graph(&self, span: Span, invocation: &[InvocationSite]) -> Self {
        fn copy(
            value: &Datum,
            prototype: &Origin,
            regions: &mut BTreeMap<Region, Region>,
            member: bool,
        ) -> Datum {
            let mut roots = Vec::new();
            for original in &value.roots {
                let index = regions.len();
                let region = regions.entry(original.region.clone()).or_insert_with(|| {
                    let mut region = Region::returned(
                        prototype.region.source,
                        AllocationIdentity {
                            index,
                            summarized: original.region.summarized(),
                        },
                    );
                    region.set_invocation(&prototype.region.invocation);
                    region
                });
                roots.push(Origin {
                    region: region.clone(),
                    array_extent: original.array_extent,
                    snapshot_provider: original.snapshot_provider,
                    function_instance: original.function_instance,
                    clone_member: member,
                    branches: original.branches.clone(),
                    variant: original.variant.clone(),
                    ..prototype.clone()
                });
            }
            let array_len = roots.first().and_then(|root| {
                let extent = root.array_extent?;
                (extent.exact && roots.iter().all(|root| root.array_extent == Some(extent)))
                    .then_some(extent.minimum)
            });
            let members = if value.environments.is_empty() {
                value
                    .members
                    .iter()
                    .map(|(key, value)| (key.clone(), copy(value, prototype, regions, true)))
                    .collect()
            } else {
                // A callable keeps the immutable sources in its environment.
                value.members.clone()
            };
            Datum::from_inner(DatumInner {
                requires_new: !roots.is_empty(),
                roots,
                members,
                array_len,
                latent_effects: value.latent_effects.clone(),
                latent_effect_vars: value.latent_effect_vars.clone(),
                latent_direct_effect_vars: value.latent_direct_effect_vars.clone(),
                latent_open_effect: value.latent_open_effect,
                latent_direct_open_effect: value.latent_direct_open_effect,
                environments: value.environments.clone(),
                invocations: value.invocations.clone(),
                live_callable_state: value.live_callable_state,
                result_fresh: value.result_fresh,
                ..DatumInner::default()
            })
        }

        let mut fresh = Self::source(span, Access::Mut, true);
        let Some(prototype) = fresh.roots.first_mut() else {
            return fresh;
        };
        prototype.region.set_invocation(invocation);
        if self.roots.is_empty() {
            return fresh;
        }
        copy(self, prototype, &mut BTreeMap::new(), false)
    }

    pub(crate) fn surviving_publications(
        &self,
        owner: Span,
        caller_root: bool,
        visit: &mut impl FnMut(&Self),
    ) {
        if self
            .publications
            .get(&owner)
            .is_some_and(|&existing| caller_root || existing)
        {
            visit(self);
        } else {
            for member in self.members.values() {
                member.surviving_publications(owner, caller_root, visit);
            }
        }
    }

    pub(crate) fn writers(&self) -> bool {
        !self.roots.is_empty() && self.roots.iter().all(|root| root.mode.writes())
    }

    pub(crate) fn returns_call_scoped_writer(&self, mode: Mode) -> bool {
        let call_scoped_writer =
            |origin: &Origin| origin.call_scoped_access && origin.mode.writes();
        (matches!(mode, Mode::Via | Mode::New | Mode::Shared)
            && self.roots.iter().any(call_scoped_writer))
            || self
                .members
                .values()
                .flat_map(Self::origins)
                .any(call_scoped_writer)
    }

    pub(crate) fn detach_handed_off_paths(&mut self) {
        let ended: BTreeSet<_> = self
            .roots
            .iter()
            .flat_map(|origin| origin.dependencies.iter().copied())
            .collect();
        self.transform(&mut |origin| {
            origin.dependencies.retain(|token| !ended.contains(token));
        });
        for root in &mut self.roots {
            root.new = true;
            root.inherits_mode = false;
            root.reception.clear();
        }
        self.requires_new = true;
    }

    pub(crate) fn all_linear(&self) -> BTreeSet<LinearOccurrence> {
        let mut out = self.linear.clone();
        for member in self.members.values() {
            out.extend(member.all_linear());
        }
        out
    }

    pub(crate) fn clear_linear(&mut self) {
        self.linear.clear();
        for member in self.members.values_mut() {
            member.clear_linear();
        }
    }

    pub(crate) fn age_linear(&mut self, age_choices: impl Fn(&mut Choices) + Copy) {
        self.linear = std::mem::take(&mut self.linear)
            .into_iter()
            .map(|mut occ| {
                age_choices(&mut occ.created_in);
                occ
            })
            .collect();
        for member in self.members.values_mut() {
            member.age_linear(age_choices);
        }
    }

    pub(crate) fn root_dependencies(&self) -> impl Iterator<Item = Span> + '_ {
        self.roots.iter().flat_map(|origin| {
            origin
                .dependency_spans()
                .chain(std::iter::once(origin.region.source))
        })
    }
}

pub(super) fn merge_member(members: &mut BTreeMap<Region, Datum>, slot: Region, member: Datum) {
    match members.entry(slot) {
        std::collections::btree_map::Entry::Occupied(mut entry) => {
            let value = entry.get_mut();
            *value = std::mem::take(value).joined(member);
        }
        std::collections::btree_map::Entry::Vacant(entry) => {
            entry.insert(member);
        }
    }
}

pub(super) fn join_member(left: Option<Datum>, right: Datum) -> Option<Datum> {
    Some(match left {
        Some(left) => left.joined(right),
        None => right,
    })
}
