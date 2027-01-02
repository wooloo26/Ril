use std::collections::HashMap;

use lang_hir::{DefinitionId, DefinitionKind, Intrinsic, PrimitivePhase};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Argument, Expr, ExprId, StmtKind};

use super::{
    Budget, Eval, Frame, Place, Signal, Values, builtins::eval_text, defect, none, nonstatic,
};
use crate::{
    GenericValue, Ty, Value,
    check::{Checker, Env, Phase},
    value::ieee_equal,
};

pub(super) enum StaticCallee<'a> {
    Path(&'a syntax::Path),
    Bound(HashMap<DefinitionId, GenericValue>),
}

fn ty_needs_reeval(ty: &Ty) -> bool {
    match ty {
        Ty::Unknown | Ty::Infer(_) | Ty::Projection(..) | Ty::Computed(_) => true,
        Ty::Array(m) => ty_needs_reeval(&m.ty),
        Ty::Tuple(items) => items.iter().any(|m| ty_needs_reeval(&m.ty)),
        Ty::Record(fields, _) => fields.values().any(|m| ty_needs_reeval(&m.ty)),
        Ty::Map(k, v) => ty_needs_reeval(k) || ty_needs_reeval(&v.ty),
        Ty::Set(e) => ty_needs_reeval(e),
        Ty::Adt(adt) => adt.arguments.iter().any(|a| match a {
            GenericValue::Type(t) => ty_needs_reeval(t),
            _ => false,
        }),
        Ty::Refined(inner, _) | Ty::TypeValue(Some(inner)) => ty_needs_reeval(inner),
        _ => false,
    }
}

impl Checker<'_> {
    // Direct calls and static callbacks share the enclosing evaluation budget.
    fn eval_static_intrinsic(
        &mut self,
        env: &Env,
        intrinsic: Intrinsic,
        args: Vec<Value>,
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        if let Some(result) = eval_text(intrinsic, &args, span) {
            return result;
        }
        match intrinsic {
            Intrinsic::MacroInputRun => {
                let [Value::Array(nodes)] = args.as_slice() else {
                    return Err(nonstatic(span));
                };
                crate::macro_tokens::input_run(nodes, fuel, span)
            }
            _ => self.eval_primitive(env, intrinsic, args, span),
        }
    }

    fn order_primitive_args(
        &self,
        id: DefinitionId,
        args: Vec<(Option<String>, Value)>,
        span: Span,
    ) -> Eval<Vec<Value>> {
        if !args.iter().any(|(label, _)| label.is_some()) {
            return Ok(args.into_iter().map(|(_, value)| value).collect());
        }
        let def = self.hir.definition(id);
        let Some(stmt) = def.stmt else {
            return Ok(args.into_iter().map(|(_, value)| value).collect());
        };
        let StmtKind::Function(fun) = &self.ast(def.name.span.file).stmt(stmt).value.kind else {
            return Ok(args.into_iter().map(|(_, value)| value).collect());
        };
        let params = &fun.signature.params;
        let mut bound = vec![None; params.len()];
        for (label, value) in args {
            let index = if let Some(label) = label {
                params
                    .iter()
                    .position(|p| p.name.as_ref().is_some_and(|name| name.value == label))
            } else {
                bound.iter().position(Option::is_none)
            };
            let Some(slot) = index.and_then(|i| bound.get_mut(i)) else {
                return Err(nonstatic(span));
            };
            if slot.replace(value).is_some() {
                return Err(nonstatic(span));
            }
        }
        let mut out = Vec::with_capacity(params.len());
        for (param, value) in params.iter().zip(bound) {
            if let Some(value) = value {
                out.push(value);
            } else if param.default.is_none() {
                return Err(nonstatic(span));
            }
        }
        Ok(out)
    }

    pub(super) fn eval_args(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        args: &[Argument],
        fuel: &mut Budget,
    ) -> Eval<Vec<(Option<String>, Value)>> {
        args.iter()
            .map(|arg| {
                Ok((
                    arg.name.as_ref().map(|name| name.value.clone()),
                    self.evaluate(env, slots, arg.value, fuel)?,
                ))
            })
            .collect()
    }

    pub(super) fn eval_wrap(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        path: &syntax::Path,
        args: &[Argument],
        _span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        let mut values: Vec<_> = self
            .eval_args(env, slots, args, fuel)?
            .into_iter()
            .map(|(_, value)| value)
            .collect();
        if let Some(id) = self.resolve(path.span)
            && let [Value::Record(record)] = values.as_mut_slice()
            && let [arg] = args
            && matches!(
                self.ast(env.ctx.file).expr(arg.value).value,
                Expr::Record { name: None, .. }
            )
        {
            let def = self.hir.definition(id);
            if let Some(stmt) = def.stmt {
                let def_file = def.name.span.file;
                let def_scope = def.scope;
                let defaults: Vec<(String, ExprId)> =
                    match &self.ast(def_file).stmt(stmt).value.kind {
                        StmtKind::Type(decl) => match decl.definition {
                            syntax::TypeDefinition::Data(ty_id) => {
                                let ast = self.ast(def_file);
                                let peeled = lang_hir::Program::peel_refined_ty(ast, ty_id);
                                if let syntax::Type::Record { fields, .. } = &ast.ty(peeled).value {
                                    fields
                                        .iter()
                                        .filter_map(|f| {
                                            f.default
                                                .filter(|_| !record.contains_key(&f.name.value))
                                                .map(|d| (f.name.value.clone(), d))
                                        })
                                        .collect()
                                } else {
                                    Vec::new()
                                }
                            }
                            _ => Vec::new(),
                        },
                        _ => Vec::new(),
                    };
                if !defaults.is_empty() {
                    let mut def_env = Env::new(def_file, def_scope);
                    def_env.ctx.phase = env.ctx.phase;
                    let mut def_slots = Frame::default();
                    for (field_name, default_expr) in defaults {
                        let val =
                            self.evaluate(&mut def_env, &mut def_slots, default_expr, fuel)?;
                        record.insert(field_name, val);
                    }
                }
            }
        }
        match values.len() {
            0 => Ok(Value::Unit),
            1 => Ok(values.pop().unwrap_or(Value::Unit)),
            _ => Ok(Value::Tuple(values)),
        }
    }

    pub(super) fn eval_call(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        callee: ExprId,
        args: &[Argument],
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        let node = self.ast(env.ctx.file).expr(callee);
        if let Expr::Path(path) = &node.value {
            if let Some((tag, _)) = self.adts.resolved_sum_variants.get(&path.span).cloned() {
                let mut values: Vec<_> = self
                    .eval_args(env, slots, args, fuel)?
                    .into_iter()
                    .map(|(_, value)| value)
                    .collect();
                if values.is_empty()
                    && matches!(self.types.get(&self.ast(env.ctx.file).expr(callee).span),
                        Some(Ty::Callable(call)) if matches!(call.parameters.as_slice(), [parameter] if self.normalize(&parameter.ty) == Ty::Unit))
                {
                    values.push(Value::Unit);
                }
                if self.packed_tuple_payloads.contains(&span) {
                    return Ok(Value::Tag(tag, vec![Value::Tuple(values)]));
                } else if self.tuple_payloads.contains_key(&span)
                    && let [Value::Tuple(items)] = values.as_slice()
                {
                    return Ok(Value::Tag(tag, items.clone()));
                } else {
                    return Ok(Value::Tag(tag, values));
                }
            }
            let id = self.resolve(path.span).ok_or_else(|| nonstatic(span))?;
            let def = self.hir.definition(id);
            let name = def.name.value.as_str();
            match def.kind {
                DefinitionKind::Primitive(PrimitivePhase::Runtime) => Err(Signal::Error(
                    Code::E0810,
                    span,
                    "runtime primitive in static evaluation",
                )),
                DefinitionKind::Primitive(_) => {
                    match self.hir.intrinsic(id) {
                        Some(intrinsic @ (Intrinsic::MetaEmbedStr | Intrinsic::MetaEmbedBytes)) => {
                            let [path_arg] = args else {
                                return Err(nonstatic(span));
                            };
                            fuel.step(span)?;
                            let path_span = self.ast(env.ctx.file).expr(path_arg.value).span;
                            // Parentheses enclosing a strict input can belong to
                            // its recipient. The callee itself owns the read.
                            let callee_span = path.span;
                            let Value::Str(raw_path) =
                                self.evaluate(env, slots, path_arg.value, fuel)?
                            else {
                                return Err(nonstatic(path_span));
                            };
                            self.eval_embed_resource(
                                intrinsic == Intrinsic::MetaEmbedStr,
                                &raw_path,
                                path_span,
                                callee_span,
                            )
                        }
                        Some(Intrinsic::ArrayPush) => {
                            let [array, item] = args else {
                                return Err(nonstatic(span));
                            };
                            fuel.step(span)?;
                            let place = self.eval_place(env, slots, array.value, fuel)?;
                            let item = self.evaluate(env, slots, item.value, fuel)?;
                            let Value::Array(items) = place.slot(slots, false)? else {
                                return Err(defect(span, "static Array::push requires an array"));
                            };
                            items.make_mut().push(item);
                            Ok(Value::Unit)
                        }
                        Some(Intrinsic::BytesCopySlice) => {
                            let [dst_arg, dst_off_arg, src_arg, src_off_arg, cnt_arg] = args else {
                                return Err(nonstatic(span));
                            };
                            fuel.step(span)?;
                            let place = self.eval_place(env, slots, dst_arg.value, fuel)?;
                            let Value::Int(dst_off_i) =
                                self.evaluate(env, slots, dst_off_arg.value, fuel)?
                            else {
                                return Err(defect(
                                    span,
                                    "static Bytes::copy_slice offset must be int",
                                ));
                            };
                            let src_val = self.evaluate(env, slots, src_arg.value, fuel)?;
                            let Value::Int(src_off_i) =
                                self.evaluate(env, slots, src_off_arg.value, fuel)?
                            else {
                                return Err(defect(
                                    span,
                                    "static Bytes::copy_slice offset must be int",
                                ));
                            };
                            let Value::Int(cnt_i) =
                                self.evaluate(env, slots, cnt_arg.value, fuel)?
                            else {
                                return Err(defect(
                                    span,
                                    "static Bytes::copy_slice count must be int",
                                ));
                            };
                            let (Some(doff), Some(soff), Some(cnt)) = (
                                num_traits::ToPrimitive::to_usize(&dst_off_i),
                                num_traits::ToPrimitive::to_usize(&src_off_i),
                                num_traits::ToPrimitive::to_usize(&cnt_i),
                            ) else {
                                return Err(defect(
                                    span,
                                    "static Bytes::copy_slice range out of bounds",
                                ));
                            };
                            let src_bytes: Vec<u8> = match src_val {
                                Value::Bytes(b) => {
                                    let Some(sub) =
                                        soff.checked_add(cnt).and_then(|e| b.get(soff..e))
                                    else {
                                        return Err(defect(
                                            span,
                                            "static Bytes::copy_slice src out of bounds",
                                        ));
                                    };
                                    sub.to_vec()
                                }
                                Value::Array(items) => {
                                    let values = items.as_values();
                                    let Some(sub) =
                                        soff.checked_add(cnt).and_then(|e| values.get(soff..e))
                                    else {
                                        return Err(defect(
                                            span,
                                            "static Bytes::copy_slice src out of bounds",
                                        ));
                                    };
                                    let Some(v) = sub
                                        .iter()
                                        .map(|x| match x {
                                            Value::Int(n) => num_traits::ToPrimitive::to_u8(n),
                                            _ => None,
                                        })
                                        .collect::<Option<Vec<_>>>()
                                    else {
                                        return Err(defect(
                                            span,
                                            "static Bytes::copy_slice src element not U8",
                                        ));
                                    };
                                    v
                                }
                                _ => {
                                    return Err(defect(
                                        span,
                                        "static Bytes::copy_slice requires byte sequence",
                                    ));
                                }
                            };
                            let Value::Array(dst_items) = place.slot(slots, false)? else {
                                return Err(defect(
                                    span,
                                    "static Bytes::copy_slice requires mutable U8 array",
                                ));
                            };
                            let Some(dst_sub) = doff
                                .checked_add(cnt)
                                .and_then(|e| dst_items.make_mut().get_mut(doff..e))
                            else {
                                return Err(defect(
                                    span,
                                    "static Bytes::copy_slice dst out of bounds",
                                ));
                            };
                            for (slot, b) in dst_sub.iter_mut().zip(src_bytes) {
                                *slot = Value::Int(num_bigint::BigInt::from(b));
                            }
                            Ok(Value::Unit)
                        }
                        Some(Intrinsic::BytesExtendSlice) => {
                            let [dst_arg, src_arg, off_arg, cnt_arg] = args else {
                                return Err(nonstatic(span));
                            };
                            fuel.step(span)?;
                            let place = self.eval_place(env, slots, dst_arg.value, fuel)?;
                            let src_val = self.evaluate(env, slots, src_arg.value, fuel)?;
                            let Value::Int(off_i) =
                                self.evaluate(env, slots, off_arg.value, fuel)?
                            else {
                                return Err(defect(
                                    span,
                                    "static Bytes::extend_slice offset must be int",
                                ));
                            };
                            let Value::Int(cnt_i) =
                                self.evaluate(env, slots, cnt_arg.value, fuel)?
                            else {
                                return Err(defect(
                                    span,
                                    "static Bytes::extend_slice count must be int",
                                ));
                            };
                            let (Some(off), Some(cnt)) = (
                                num_traits::ToPrimitive::to_usize(&off_i),
                                num_traits::ToPrimitive::to_usize(&cnt_i),
                            ) else {
                                return Err(defect(
                                    span,
                                    "static Bytes::extend_slice range out of bounds",
                                ));
                            };
                            let src_bytes: Vec<u8> = match src_val {
                                Value::Bytes(b) => {
                                    let Some(sub) =
                                        off.checked_add(cnt).and_then(|e| b.get(off..e))
                                    else {
                                        return Err(defect(
                                            span,
                                            "static Bytes::extend_slice src out of bounds",
                                        ));
                                    };
                                    sub.to_vec()
                                }
                                Value::Array(items) => {
                                    let values = items.as_values();
                                    let Some(sub) =
                                        off.checked_add(cnt).and_then(|e| values.get(off..e))
                                    else {
                                        return Err(defect(
                                            span,
                                            "static Bytes::extend_slice src out of bounds",
                                        ));
                                    };
                                    let Some(v) = sub
                                        .iter()
                                        .map(|x| match x {
                                            Value::Int(n) => num_traits::ToPrimitive::to_u8(n),
                                            _ => None,
                                        })
                                        .collect::<Option<Vec<_>>>()
                                    else {
                                        return Err(defect(
                                            span,
                                            "static Bytes::extend_slice src element not U8",
                                        ));
                                    };
                                    v
                                }
                                _ => {
                                    return Err(defect(
                                        span,
                                        "static Bytes::extend_slice requires byte sequence",
                                    ));
                                }
                            };
                            let Value::Array(dst_items) = place.slot(slots, false)? else {
                                return Err(defect(
                                    span,
                                    "static Bytes::extend_slice requires mutable U8 array",
                                ));
                            };
                            dst_items.make_mut().extend(
                                src_bytes
                                    .into_iter()
                                    .map(|b| Value::Int(num_bigint::BigInt::from(b))),
                            );
                            Ok(Value::Unit)
                        }
                        Some(Intrinsic::BytesExtendStr) => {
                            let [dst_arg, str_arg] = args else {
                                return Err(nonstatic(span));
                            };
                            fuel.step(span)?;
                            let place = self.eval_place(env, slots, dst_arg.value, fuel)?;
                            let Value::Str(s) = self.evaluate(env, slots, str_arg.value, fuel)?
                            else {
                                return Err(defect(span, "static Bytes::extend_str requires str"));
                            };
                            let Value::Array(dst_items) = place.slot(slots, false)? else {
                                return Err(defect(
                                    span,
                                    "static Bytes::extend_str requires mutable U8 array",
                                ));
                            };
                            dst_items.make_mut().extend(
                                s.as_bytes()
                                    .iter()
                                    .map(|&b| Value::Int(num_bigint::BigInt::from(b))),
                            );
                            Ok(Value::Unit)
                        }
                        Some(Intrinsic::ArrayPop) => {
                            let [array] = args else {
                                return Err(nonstatic(span));
                            };
                            fuel.step(span)?;
                            let place = self.eval_place(env, slots, array.value, fuel)?;
                            let Value::Array(items) = place.slot(slots, false)? else {
                                return Err(defect(span, "static Array::pop requires an array"));
                            };
                            Ok(items
                                .make_mut()
                                .pop()
                                .map_or_else(none, |item| Value::Tag("Some".into(), vec![item])))
                        }
                        Some(Intrinsic::ArrayTruncate) => {
                            let [array, new_len_arg] = args else {
                                return Err(nonstatic(span));
                            };
                            fuel.step(span)?;
                            let place = self.eval_place(env, slots, array.value, fuel)?;
                            let Value::Int(new_len) =
                                self.evaluate(env, slots, new_len_arg.value, fuel)?
                            else {
                                return Err(defect(
                                    span,
                                    "static Array::truncate length must be int",
                                ));
                            };
                            let Value::Array(items) = place.slot(slots, false)? else {
                                return Err(defect(
                                    span,
                                    "static Array::truncate requires an array",
                                ));
                            };
                            if let Some(limit) = num_traits::ToPrimitive::to_usize(&new_len) {
                                items.make_mut().truncate(limit);
                            }
                            Ok(Value::Unit)
                        }
                        Some(Intrinsic::ArraySwap) => {
                            let [array, i_arg, j_arg] = args else {
                                return Err(nonstatic(span));
                            };
                            fuel.step(span)?;
                            let place = self.eval_place(env, slots, array.value, fuel)?;
                            let Value::Int(i_val) = self.evaluate(env, slots, i_arg.value, fuel)?
                            else {
                                return Err(defect(span, "static Array::swap index must be int"));
                            };
                            let Value::Int(j_val) = self.evaluate(env, slots, j_arg.value, fuel)?
                            else {
                                return Err(defect(span, "static Array::swap index must be int"));
                            };
                            let Value::Array(items) = place.slot(slots, false)? else {
                                return Err(defect(span, "static Array::swap requires an array"));
                            };
                            let (Some(i), Some(j)) = (
                                num_traits::ToPrimitive::to_usize(&i_val),
                                num_traits::ToPrimitive::to_usize(&j_val),
                            ) else {
                                return Err(defect(span, "static Array::swap index out of bounds"));
                            };
                            if i < items.len() && j < items.len() {
                                items.make_mut().swap(i, j);
                                Ok(Value::Unit)
                            } else {
                                Err(defect(span, "static Array::swap index out of bounds"))
                            }
                        }
                        Some(Intrinsic::ArrayReverse) => {
                            let [array] = args else {
                                return Err(nonstatic(span));
                            };
                            fuel.step(span)?;
                            let place = self.eval_place(env, slots, array.value, fuel)?;
                            let Value::Array(items) = place.slot(slots, false)? else {
                                return Err(defect(
                                    span,
                                    "static Array::reverse requires an array",
                                ));
                            };
                            items.make_mut().reverse();
                            Ok(Value::Unit)
                        }
                        Some(Intrinsic::ArraySort) => {
                            let [array] = args else {
                                return Err(nonstatic(span));
                            };
                            fuel.step(span)?;
                            let place = self.eval_place(env, slots, array.value, fuel)?;
                            let Value::Array(items) = place.slot(slots, false)? else {
                                return Err(defect(span, "static Array::sort requires an array"));
                            };
                            items.make_mut().sort_by(|a, b| match (a, b) {
                                (Value::Int(x), Value::Int(y)) => x.cmp(y),
                                (Value::F32(xb), Value::F32(yb)) => {
                                    let (x, y) = (f32::from_bits(*xb), f32::from_bits(*yb));
                                    match (x.is_nan(), y.is_nan()) {
                                        (true, true) => std::cmp::Ordering::Equal,
                                        (true, false) => std::cmp::Ordering::Greater,
                                        (false, true) => std::cmp::Ordering::Less,
                                        (false, false) => {
                                            x.partial_cmp(&y).unwrap_or(std::cmp::Ordering::Equal)
                                        }
                                    }
                                }
                                (Value::F64(xb), Value::F64(yb)) => {
                                    let (x, y) = (f64::from_bits(*xb), f64::from_bits(*yb));
                                    match (x.is_nan(), y.is_nan()) {
                                        (true, true) => std::cmp::Ordering::Equal,
                                        (true, false) => std::cmp::Ordering::Greater,
                                        (false, true) => std::cmp::Ordering::Less,
                                        (false, false) => {
                                            x.partial_cmp(&y).unwrap_or(std::cmp::Ordering::Equal)
                                        }
                                    }
                                }
                                (Value::Str(x), Value::Str(y)) => x.cmp(y),
                                (Value::Bytes(x), Value::Bytes(y)) => x.cmp(y),
                                _ => std::cmp::Ordering::Equal,
                            });
                            Ok(Value::Unit)
                        }
                        Some(Intrinsic::SetEmpty) => {
                            fuel.step(span)?;
                            Ok(Value::Map(Vec::new()))
                        }
                        Some(Intrinsic::MapReplace | Intrinsic::SetRawInsert) => {
                            let [map, key, value] = args else {
                                return Err(nonstatic(span));
                            };
                            fuel.step(span)?;
                            let place = self.eval_place(env, slots, map.value, fuel)?;
                            let key = self.evaluate(env, slots, key.value, fuel)?;
                            let value = self.evaluate(env, slots, value.value, fuel)?;
                            let Value::Map(entries) = place.slot(slots, false)? else {
                                return Err(defect(span, "static Map::replace requires a map"));
                            };
                            let previous = if let Some((_, existing)) = entries
                                .iter_mut()
                                .find(|(stored, _)| ieee_equal(stored, &key))
                            {
                                Some(std::mem::replace(existing, value))
                            } else {
                                entries.push((key, value));
                                None
                            };
                            Ok(previous
                                .map_or_else(none, |item| Value::Tag("Some".into(), vec![item])))
                        }
                        Some(Intrinsic::MapRemove | Intrinsic::SetRawRemove) => {
                            let [map, key] = args else {
                                return Err(nonstatic(span));
                            };
                            fuel.step(span)?;
                            let place = self.eval_place(env, slots, map.value, fuel)?;
                            let key = self.evaluate(env, slots, key.value, fuel)?;
                            let Value::Map(entries) = place.slot(slots, false)? else {
                                return Err(defect(span, "static Map::remove requires a map"));
                            };
                            let removed = entries
                                .iter()
                                .position(|(stored, _)| ieee_equal(stored, &key))
                                .map(|index| entries.remove(index).1);
                            Ok(removed
                                .map_or_else(none, |item| Value::Tag("Some".into(), vec![item])))
                        }
                        Some(Intrinsic::MapPopEntry | Intrinsic::SetRawPopEntry) => {
                            let [map] = args else {
                                return Err(nonstatic(span));
                            };
                            fuel.step(span)?;
                            let place = self.eval_place(env, slots, map.value, fuel)?;
                            let Value::Map(entries) = place.slot(slots, false)? else {
                                return Err(defect(span, "static Map::pop_entry requires a map"));
                            };
                            Ok(entries.pop().map_or_else(none, |(k, v)| {
                                Value::Tag("Some".into(), vec![Value::Tuple(vec![k, v])])
                            }))
                        }
                        Some(Intrinsic::MapKeys | Intrinsic::SetToArray) => {
                            fuel.step(span)?;
                            let raw_args = self.eval_args(env, slots, args, fuel)?;
                            let ordered = self.order_primitive_args(id, raw_args, span)?;
                            let [Value::Map(entries)] = ordered.as_slice() else {
                                return Err(defect(span, "static Map::keys requires a map"));
                            };
                            Ok(Value::Array(
                                entries.iter().map(|(k, _)| k.clone()).collect(),
                            ))
                        }
                        Some(Intrinsic::MapEntries) => {
                            fuel.step(span)?;
                            let raw_args = self.eval_args(env, slots, args, fuel)?;
                            let ordered = self.order_primitive_args(id, raw_args, span)?;
                            let [Value::Map(entries)] = ordered.as_slice() else {
                                return Err(defect(span, "static Map::entries requires a map"));
                            };
                            Ok(Value::Array(
                                entries
                                    .iter()
                                    .map(|(k, v)| Value::Tuple(vec![k.clone(), v.clone()]))
                                    .collect(),
                            ))
                        }
                        Some(Intrinsic::StringRepr) => {
                            let [argument] = args else {
                                return Err(nonstatic(span));
                            };
                            fuel.step(span)?;
                            let value = self.evaluate(env, slots, argument.value, fuel)?;
                            let argument_span = self.ast(env.ctx.file).expr(argument.value).span;
                            let ty = self
                                .types
                                .get(&argument_span)
                                .cloned()
                                .unwrap_or_else(|| self.expr(env, argument.value, None));
                            Ok(Value::Str(
                                crate::inspect::Plan::build(self, env, &ty).render(&value),
                            ))
                        }
                        Some(intrinsic) => {
                            fuel.step(span)?;
                            let raw_args = if intrinsic == Intrinsic::ReflectAttrs {
                                let mut evaluated = Vec::with_capacity(args.len());
                                for (idx, arg) in args.iter().enumerate() {
                                    let is_target_arg =
                                        arg.name.as_ref().map_or(idx == 0, |n| n.value == "target");
                                    let val = if is_target_arg
                                        && let Expr::Quote(syntax::QuoteTarget::Type(ty_id)) =
                                            &self.ast(env.ctx.file).expr(arg.value).value
                                        && let syntax::Type::Project { base, field } =
                                            self.ast(env.ctx.file).ty(*ty_id).value.clone()
                                    {
                                        self.eval_field_entity(
                                            env, slots, base, &field, span, fuel,
                                        )?
                                    } else {
                                        self.evaluate(env, slots, arg.value, fuel)?
                                    };
                                    evaluated
                                        .push((arg.name.as_ref().map(|n| n.value.clone()), val));
                                }
                                evaluated
                            } else {
                                self.eval_args(env, slots, args, fuel)?
                            };
                            let ordered = self.order_primitive_args(id, raw_args, span)?;
                            match intrinsic {
                                Intrinsic::ReflectAttrs
                                | Intrinsic::ReflectOps
                                | Intrinsic::ReflectFns => {
                                    self.eval_reflect(env, intrinsic, &ordered, span)
                                }
                                Intrinsic::ReflectDefaultValue => {
                                    self.eval_default_value(env, &ordered, span, fuel)
                                }
                                _ => {
                                    self.eval_static_intrinsic(env, intrinsic, ordered, span, fuel)
                                }
                            }
                        }
                        None => Err(nonstatic(span)),
                    }
                }
                DefinitionKind::Variant(_) => {
                    let mut values: Vec<_> = self
                        .eval_args(env, slots, args, fuel)?
                        .into_iter()
                        .map(|(_, value)| value)
                        .collect();
                    if values.is_empty()
                        && matches!(self.types.get(&self.ast(env.ctx.file).expr(callee).span),
                            Some(Ty::Callable(call)) if matches!(call.parameters.as_slice(), [parameter] if self.normalize(&parameter.ty) == Ty::Unit))
                    {
                        values.push(Value::Unit);
                    }
                    if self.packed_tuple_payloads.contains(&span) {
                        Ok(Value::Tag(name.into(), vec![Value::Tuple(values)]))
                    } else if self.tuple_payloads.contains_key(&span)
                        && let [Value::Tuple(items)] = values.as_slice()
                    {
                        Ok(Value::Tag(name.into(), items.clone()))
                    } else {
                        Ok(Value::Tag(name.into(), values))
                    }
                }
                DefinitionKind::Function => {
                    let mut evaluated = Vec::with_capacity(args.len());
                    for arg in args {
                        let place = if arg.mode == syntax::Mode::Mut {
                            self.eval_place(env, slots, arg.value, fuel).ok()
                        } else {
                            None
                        };
                        let value = self.evaluate(env, slots, arg.value, fuel)?;
                        evaluated.push((
                            arg.name.as_ref().map(|name| name.value.clone()),
                            value,
                            place,
                        ));
                    }
                    self.eval_function_with_writeback(
                        env,
                        Some(slots),
                        id,
                        StaticCallee::Path(path),
                        evaluated,
                        span,
                        fuel,
                    )
                }
                DefinitionKind::Local => {
                    let values = self
                        .eval_args(env, slots, args, fuel)?
                        .into_iter()
                        .map(|(_, value)| value)
                        .collect();
                    let callee_val = self.evaluate(env, slots, callee, fuel)?;
                    match callee_val {
                        Value::Closure(callable) => {
                            self.eval_static_callable(env, *callable, values, span, fuel)
                        }
                        _ => Err(nonstatic(span)),
                    }
                }
                _ => Err(nonstatic(span)),
            }
        } else {
            let values = self
                .eval_args(env, slots, args, fuel)?
                .into_iter()
                .map(|(_, value)| value)
                .collect();
            self.eval_closure(env, slots, callee, values, span, fuel)
        }
    }

    pub(super) fn eval_derive_expr(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        (base_expr, draft, body): (ExprId, &syntax::Name, ExprId),
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        let base = self.evaluate(env, slots, base_expr, fuel)?;
        fuel.step(span)?;
        let draft_id = if draft.value != "_" {
            self.hir.def_by_name_span(draft.span)
        } else {
            None
        };
        let Some(id) = draft_id else {
            self.evaluate(env, slots, body, fuel)?;
            return Ok(base);
        };
        let previous = slots.locals.insert(id, base);
        let outer_places = slots.draft_places.clone();
        slots.draft_places.insert(
            id,
            Place {
                root: id,
                path: Vec::new(),
                span,
            },
        );
        let result = self.evaluate(env, slots, body, fuel);
        slots.draft_places = outer_places;
        let updated = slots.locals.remove(&id);
        if let Some(previous) = previous {
            slots.locals.insert(id, previous);
        }
        match result {
            Ok(_) => updated.ok_or_else(|| nonstatic(span)),
            Err(signal) => Err(signal),
        }
    }

    pub(super) fn eval_function(
        &mut self,
        env: &Env,
        id: DefinitionId,
        callee: StaticCallee<'_>,
        args: Vec<(Option<String>, Value)>,
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        let args = args
            .into_iter()
            .map(|(label, value)| (label, value, None))
            .collect();
        self.eval_function_with_writeback(env, None, id, callee, args, span, fuel)
    }

    pub(super) fn resolved_static_generics(
        &self,
        env: &Env,
        span: Span,
    ) -> HashMap<DefinitionId, GenericValue> {
        let Some(arguments) = self.generic_arguments.get(&span) else {
            return HashMap::new();
        };
        arguments
            .iter()
            .map(|(&id, arg)| {
                let argument = match arg {
                    GenericValue::Type(ty) => {
                        let substituted =
                            crate::check::substitute(&self.normalize(ty), &env.generics.values);
                        GenericValue::Type(self.normalize(&substituted))
                    }
                    value => value.clone(),
                };
                (id, argument)
            })
            .collect()
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_eval_fn_generics(
        &mut self,
        env: &Env,
        caller_slots: Option<&mut Frame>,
        id: DefinitionId,
        fun: &syntax::Function,
        callee_path: Option<&syntax::Path>,
        args: &[(Option<String>, Value, Option<Place>)],
        local: &mut Env,
        fuel: &mut Budget,
    ) -> Eval<()> {
        let mut arg_env = env.clone();
        if let Some(cslots) = caller_slots.as_deref() {
            for (&lid, lval) in &cslots.locals {
                arg_env
                    .generics_mut()
                    .values
                    .entry(lid)
                    .or_insert_with(|| GenericValue::Data(lval.clone()));
            }
        }
        let explicit_args = callee_path
            .and_then(|p| p.segments.last())
            .map_or(&[][..], |s| s.arguments.as_slice());
        let mut empty_frame = Frame::default();
        let slots_ref: &mut Frame = match caller_slots {
            Some(s) => s,
            None => &mut empty_frame,
        };
        let mut subst = std::collections::HashMap::new();
        let mut unbound_type_params = Vec::new();
        let diags_before = self.diagnostics.len();

        for (idx, param) in fun.generics.iter().enumerate() {
            if param.is_effect {
                continue;
            }
            let Some(pid) = self.resolve(param.name.span) else {
                continue;
            };
            let is_value_or_mode = param
                .name
                .value
                .starts_with(|c: char| c.is_ascii_lowercase() || c == '_');
            let mode_kind = param.bound.first().and_then(|&bound| {
                let syntax::Type::Named(path) = &self.ast(param.name.span.file).ty(bound).value
                else {
                    return None;
                };
                let bid = self.resolve(path.span)?;
                match self.hir.std_type(bid) {
                    Some(lang_hir::StdType::Slot) => Some(lang_hir::StdType::Slot),
                    Some(lang_hir::StdType::Access) => Some(lang_hir::StdType::Access),
                    _ => None,
                }
            });

            if let Some(arg) = explicit_args.get(idx) {
                if let Some(kind) = mode_kind {
                    let data = match arg {
                        syntax::GenericArg::Mode(storage) => {
                            let mm = self.member_mode(&arg_env, storage);
                            let name = if kind == lang_hir::StdType::Slot {
                                if mm.variable { "Var" } else { "Let" }
                            } else {
                                match mm.mode {
                                    syntax::Mode::Ref => "Ref",
                                    syntax::Mode::Mut => "Mut",
                                    syntax::Mode::Shared => "SharedMut",
                                    _ => "Immutable",
                                }
                            };
                            Some(Value::Tag(name.into(), Vec::new()))
                        }
                        syntax::GenericArg::Type(ty_id) => {
                            if let syntax::Type::Named(p) =
                                &self.ast(arg_env.ctx.file).ty(*ty_id).value
                            {
                                self.resolve_mode_path_value(&arg_env, p)
                            } else {
                                None
                            }
                        }
                        syntax::GenericArg::Value(expr) => {
                            self.diagnostics.truncate(diags_before);
                            let v =
                                self.eval_static_argument(&mut arg_env, slots_ref, *expr, fuel)?;
                            Some(v)
                        }
                        syntax::GenericArg::Effect(..) => None,
                    };
                    if let Some(v) = data {
                        let gv = GenericValue::Data(v);
                        subst.insert(pid, gv.clone());
                        local.generics_mut().values.insert(pid, gv);
                    }
                } else if is_value_or_mode {
                    if let Some(expr) = arg.as_value_expr() {
                        self.diagnostics.truncate(diags_before);
                        let v = self.evaluate(&mut arg_env, slots_ref, expr, fuel)?;
                        let gv = GenericValue::Data(v);
                        subst.insert(pid, gv.clone());
                        local.generics_mut().values.insert(pid, gv);
                    } else if let syntax::GenericArg::Type(ty_id) = arg
                        && let Some((cid, cspan)) =
                            self.constant_in_type_arg(arg_env.ctx.file, *ty_id)
                        && let Some(v) = self.eval_constant_def(&mut arg_env, cid, cspan)
                    {
                        self.diagnostics.truncate(diags_before);
                        let gv = GenericValue::Data(v);
                        subst.insert(pid, gv.clone());
                        local.generics_mut().values.insert(pid, gv);
                    }
                } else if let Some(ty_id) = arg.as_type_id() {
                    let raw = self.type_expr(&mut arg_env, ty_id);
                    let norm =
                        crate::check::substitute(&self.normalize(&raw), &arg_env.generics.values);
                    let gv = GenericValue::Type(norm);
                    subst.insert(pid, gv.clone());
                    local.generics_mut().values.insert(pid, gv);
                }
            } else if let Some(default_arg) = &param.default {
                if is_value_or_mode || mode_kind.is_some() {
                    if let Some(expr) = default_arg.as_value_expr() {
                        self.diagnostics.truncate(diags_before);
                        let v = self.evaluate(local, &mut Frame::default(), expr, fuel)?;
                        let gv = GenericValue::Data(v);
                        subst.insert(pid, gv.clone());
                        local.generics_mut().values.insert(pid, gv);
                    }
                } else if let Some(ty_id) = default_arg.as_type_id() {
                    let raw = self.type_expr(local, ty_id);
                    let norm =
                        crate::check::substitute(&self.normalize(&raw), &local.generics.values);
                    let gv = GenericValue::Type(norm);
                    subst.insert(pid, gv.clone());
                    local.generics_mut().values.insert(pid, gv);
                }
            } else if !is_value_or_mode && mode_kind.is_none() {
                let gv = GenericValue::Type(self.fresh());
                subst.insert(pid, gv.clone());
                local.generics_mut().values.insert(pid, gv);
                unbound_type_params.push(pid);
            }
        }

        if !unbound_type_params.is_empty() && !args.is_empty() {
            let call = self.declare_function(id);
            let mut used = vec![false; fun.signature.params.len()];
            for (label, value, _) in args {
                let param_idx = if let Some(label) = label {
                    fun.signature
                        .params
                        .iter()
                        .position(|p| p.name.as_ref().is_some_and(|name| name.value == *label))
                } else {
                    used.iter().position(|u| !*u)
                };
                let Some(pi) = param_idx else {
                    continue;
                };
                if let Some(slot) = used.get_mut(pi) {
                    *slot = true;
                }
                let Some(formal) = call.parameters.get(pi) else {
                    continue;
                };
                let actual_ty = self.value_static_ty(env, value);
                if actual_ty != Ty::Unknown {
                    let expected_ty = crate::check::substitute(&formal.ty, &subst);
                    let _ = self.fits(local, &actual_ty, &expected_ty);
                }
            }
            for pid in unbound_type_params {
                if let Some(GenericValue::Type(actual)) = subst.get(&pid) {
                    let norm = self.normalize(actual);
                    if !matches!(norm, Ty::Infer(_)) {
                        local
                            .generics_mut()
                            .values
                            .insert(pid, GenericValue::Type(norm));
                    }
                }
            }
        }
        self.diagnostics.truncate(diags_before);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_function_with_writeback(
        &mut self,
        env: &Env,
        mut caller_slots: Option<&mut Frame>,
        id: DefinitionId,
        callee: StaticCallee<'_>,
        args: Vec<(Option<String>, Value, Option<Place>)>,
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        let def = self.hir.definition(id);
        let mut local = Env::new(def.name.span.file, def.scope);
        local.ctx.caller_scope = if self.hir.is_stdlib_file(def.name.span.file) {
            Some(env.effective_scope())
        } else {
            env.ctx.caller_scope
        };
        local.generics_mut().values.clone_from(&env.generics.values);
        let ast = self.ast(local.ctx.file);
        let stmt = def.stmt.ok_or_else(|| nonstatic(span))?;
        let StmtKind::Function(fun) = &ast.stmt(stmt).value.kind else {
            return Err(nonstatic(span));
        };
        local.ctx.phase = if fun.is_meta {
            Phase::MetaValue
        } else {
            match env.ctx.phase {
                Phase::TypeEval => Phase::TypeEval,
                _ => Phase::MetaValue,
            }
        };
        if !fun.is_meta {
            let callable = self.declare_function(id);
            if !self.is_dual_phase_pure_fn(id, &callable) {
                return Err(Signal::Error(
                    Code::E0810,
                    span,
                    "impure or foreign runtime fn in static evaluation",
                ));
            }
        }
        let body = fun.body.ok_or_else(|| nonstatic(span))?;
        let fn_env = Env::new(def.name.span.file, def.scope);
        self.function(&fn_env, fun);
        local.flags.require_concrete_types = env.flags.require_concrete_types;
        let (callee_path, resolved) = match callee {
            StaticCallee::Path(path) => (Some(path), self.resolved_static_generics(env, span)),
            StaticCallee::Bound(arguments) => (None, arguments),
        };
        let unresolved = resolved.is_empty()
            || resolved
                .values()
                .any(|v| matches!(v, GenericValue::Type(ty) if ty_needs_reeval(ty)));
        if !resolved.is_empty() {
            local.generics_mut().values.extend(resolved);
        }
        if unresolved && !fun.generics.is_empty() {
            self.resolve_eval_fn_generics(
                env,
                caller_slots.as_deref_mut(),
                id,
                fun,
                callee_path,
                &args,
                &mut local,
                fuel,
            )?;
        }
        fuel.step(span)?;
        fuel.check_call_depth(span)?;
        let mut bound: Vec<Option<(Value, Option<Place>)>> = vec![None; fun.signature.params.len()];
        for (label, value, place) in args {
            let index = if let Some(label) = label {
                fun.signature
                    .params
                    .iter()
                    .position(|p| p.name.as_ref().is_some_and(|name| name.value == label))
            } else {
                bound.iter().position(Option::is_none)
            };
            let Some(slot) = index.and_then(|i| bound.get_mut(i)) else {
                return Err(nonstatic(span));
            };
            *slot = Some((value, place));
        }
        fuel.with_call_frame(span, |fuel| {
            let mut slots = Frame::default();
            let mut guards = Vec::new();
            let mut writebacks = Vec::new();
            for (param, input) in fun.signature.params.iter().zip(bound) {
                let (input, place) = if let Some((input, place)) = input {
                    (input, place)
                } else if let Some(default) = param.default {
                    (self.evaluate(&mut local, &mut slots, default, fuel)?, None)
                } else {
                    return Err(nonstatic(span));
                };
                if param.is_meta || fun.is_meta {
                    let param_guards: Vec<syntax::Path> = self
                        .ast(local.ctx.file)
                        .refined_named_guards_opt(param.ty)
                        .into_iter()
                        .cloned()
                        .collect();
                    if !param_guards.is_empty() {
                        guards.push((param_guards, input.clone()));
                    }
                }
                if let Some(id) = param.name.as_ref().and_then(|name| self.resolve(name.span)) {
                    if param.mode == syntax::Mode::Mut
                        && let Some(place) = place
                    {
                        writebacks.push((id, place));
                    }
                    slots.locals.insert(id, input);
                }
            }
            if !guards.is_empty() {
                local.generics_mut().values.extend(
                    slots
                        .locals
                        .iter()
                        .map(|(&id, value)| (id, GenericValue::Data(value.clone()))),
                );
                for (checks, input) in guards {
                    self.check_meta_input(&mut local, &checks, &input, span);
                }
            }
            let outcome = match self.evaluate(&mut local, &mut slots, body, fuel) {
                Err(Signal::Return(value)) => Ok(value),
                Err(Signal::CompileError {
                    code,
                    span: err_span,
                    message,
                }) if self.hir.is_stdlib_file(err_span.file)
                    && !self.hir.is_stdlib_file(span.file) =>
                {
                    Err(Signal::CompileError {
                        code,
                        span,
                        message,
                    })
                }
                rest => rest,
            };
            if outcome.is_ok()
                && let Some(caller_slots) = caller_slots
            {
                for (param_id, place) in writebacks {
                    if let Some(updated) = slots.locals.get(&param_id).cloned() {
                        *place.slot(caller_slots, false)? = updated;
                    }
                }
            }
            outcome
        })
    }

    pub(super) fn eval_closure(
        &mut self,
        env: &mut Env,
        slots: &mut Frame,
        id: ExprId,
        input: Vec<Value>,
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        fuel.step(span)?;
        let ast = self.ast(env.ctx.file);
        match &ast.expr(id).value {
            Expr::Closure { params, body, .. } if params.len() == input.len() => {
                let mut bindings = Values::new();
                for (param, value) in params.iter().zip(input) {
                    if let Some(pattern) = param.pattern {
                        if !self.value_pattern(env, pattern, &value, &mut bindings)? {
                            return Err(defect(span, "closure parameter pattern did not match"));
                        }
                    } else if let Some(id) =
                        param.name.as_ref().and_then(|name| self.resolve(name.span))
                    {
                        bindings.insert(id, value);
                    }
                }
                slots.locals.extend(bindings);
                match self.evaluate(env, slots, *body, fuel) {
                    Err(Signal::Return(value)) => Ok(value),
                    rest => rest,
                }
            }
            Expr::Accessor(segments) => {
                let mut input = input.into_iter();
                let mut value = input.next().ok_or_else(|| nonstatic(span))?;
                let mut optional = false;
                for (safe, step) in segments {
                    optional |= *safe;
                    if optional {
                        let Some(payload) = super::optional_payload(value, span)? else {
                            return Ok(super::none());
                        };
                        value = payload;
                    }
                    value = match step {
                        syntax::AccessorStep::Member(member) => {
                            self.eval_member(env, slots, member, value, span, fuel)?
                        }
                        syntax::AccessorStep::Raw => value,
                    };
                    if optional
                        && !(*safe
                            && matches!(
                                value,
                                Value::Tag(ref tag, _) if tag == "Some" || tag == "None"
                            ))
                    {
                        value = Value::Tag("Some".into(), vec![value]);
                    }
                }
                Ok(value)
            }
            Expr::Path(path)
                if self
                    .resolve(path.span)
                    .is_some_and(|id| self.is_meta_fn(id)) =>
            {
                let id = self
                    .resolve(path.span)
                    .unwrap_or_else(|| lang_source::ice!("resolved static callable disappeared"));
                if let Some(intrinsic) = self.hir.intrinsic(id) {
                    return self.eval_static_intrinsic(env, intrinsic, input, span, fuel);
                }
                self.eval_function(
                    env,
                    id,
                    StaticCallee::Path(path),
                    input.into_iter().map(|value| (None, value)).collect(),
                    span,
                    fuel,
                )
            }
            _ => match self.evaluate(env, slots, id, fuel)? {
                Value::Closure(callable) => {
                    self.eval_static_callable(env, *callable, input, span, fuel)
                }
                _ => Err(nonstatic(span)),
            },
        }
    }

    pub(super) fn eval_static_callable(
        &mut self,
        env: &Env,
        callable: crate::value::StaticCallable,
        input: Vec<Value>,
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        fuel.step(span)?;
        fuel.check_call_depth(span)?;
        match callable {
            crate::value::StaticCallable::Fn {
                definition: id,
                generics,
            } => {
                if let Some(intrinsic) = self.hir.intrinsic(id) {
                    return self.eval_static_intrinsic(env, intrinsic, input, span, fuel);
                }
                self.eval_function(
                    env,
                    id,
                    StaticCallee::Bound(generics),
                    input.into_iter().map(|value| (None, value)).collect(),
                    span,
                    fuel,
                )
            }
            crate::value::StaticCallable::Closure {
                file,
                scope,
                expr,
                captures,
                generics,
            } => {
                let mut local = Env::new(file, scope);
                local.ctx.phase = env.ctx.phase;
                local.ctx.caller_scope = env.ctx.caller_scope;
                local.flags.require_concrete_types = env.flags.require_concrete_types;
                local.generics_mut().values = generics.into_iter().collect();
                let mut local_slots = Frame {
                    locals: captures.into_iter().collect(),
                    ..Frame::default()
                };
                fuel.with_call_frame(span, |fuel| {
                    self.eval_closure(&mut local, &mut local_slots, expr, input, span, fuel)
                })
            }
        }
    }
}
