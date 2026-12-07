use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, ExprId, StmtKind, Type, TypeDefinition, Variant};
use num_bigint::BigInt;
use num_traits::{FromPrimitive, Signed, ToPrimitive};

use super::{Budget, Eval, Frame, Phase, Signal, defect, integer, none, nonstatic};
use crate::{
    Adt, AdtKind, Ty, Value,
    check::{Checker, Env},
    value::ieee_equal,
};

pub(super) fn eval_text(intrinsic: Intrinsic, args: &[Value], span: Span) -> Option<Eval> {
    use Intrinsic::*;
    let option = |value: Option<Value>| {
        value.map_or_else(none, |value| Value::Tag("Some".into(), vec![value]))
    };
    Some(match (intrinsic, args) {
        (StringAt, [Value::Str(text), Value::Int(index)]) => index
            .to_usize()
            .and_then(|index| {
                if text.is_ascii() {
                    text.as_bytes().get(index).copied().map(char::from)
                } else {
                    text.chars().nth(index)
                }
            })
            .map(|scalar| Value::Int(u32::from(scalar).into()))
            .ok_or_else(|| defect(span, "static String::scalar_at index is out of bounds")),
        (StringConcatMany, [Value::Array(items)]) => {
            let mut out = String::new();
            for item in items {
                let Value::Str(part) = item else {
                    return Some(Err(defect(
                        span,
                        "static String::concat_all requires []str",
                    )));
                };
                out.push_str(part);
            }
            Ok(Value::Str(out))
        }
        (StringScalars, [Value::Str(text)]) => Ok(Value::Array(
            text.chars()
                .map(|scalar| Value::Int(u32::from(scalar).into()))
                .collect(),
        )),
        (StringFromScalars, [Value::Array(items)]) => {
            let text = items
                .iter()
                .map(|value| match value {
                    Value::Int(value) => value.to_u32().and_then(char::from_u32),
                    _ => None,
                })
                .collect::<Option<String>>();
            Ok(option(text.map(Value::Str)))
        }
        (BytesFromArray, [Value::Array(items)]) => {
            let bytes = items
                .iter()
                .map(|value| match value {
                    Value::Int(value) => value.to_u8(),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>();
            Ok(option(bytes.map(Value::Bytes)))
        }
        (StringEncodeUtf8, [Value::Str(text)]) => Ok(Value::Bytes(text.as_bytes().to_vec())),
        (StringDecodeUtf8, [Value::Bytes(bytes)]) => Ok(option(
            std::str::from_utf8(bytes)
                .ok()
                .map(|text| Value::Str(text.to_owned())),
        )),
        (NumericParseF64, [Value::Str(text)]) => {
            let parsed = (!text.is_empty() && !text.as_bytes().iter().any(u8::is_ascii_whitespace))
                .then(|| text.parse::<f64>().ok().filter(|v| v.is_finite()))
                .flatten();
            Ok(option(parsed.map(|v| Value::F64(v.to_bits()))))
        }
        (MathFloor, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).floor().to_bits())),
        (MathCeil, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).ceil().to_bits())),
        (MathRound, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).round().to_bits())),
        (MathTrunc, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).trunc().to_bits())),
        (MathSqrt, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).sqrt().to_bits())),
        (MathPow, [Value::F64(a), Value::F64(b)]) => Ok(Value::F64(
            f64::from_bits(*a).powf(f64::from_bits(*b)).to_bits(),
        )),
        (MathExp, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).exp().to_bits())),
        (MathLn, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).ln().to_bits())),
        (MathSin, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).sin().to_bits())),
        (MathCos, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).cos().to_bits())),
        (MathTan, [Value::F64(bits)]) => Ok(Value::F64(f64::from_bits(*bits).tan().to_bits())),
        (MathAtan2, [Value::F64(y), Value::F64(x)]) => Ok(Value::F64(
            f64::from_bits(*y).atan2(f64::from_bits(*x)).to_bits(),
        )),
        (PlatformTargetOs, []) => Ok(Value::Str(std::env::consts::OS.to_owned())),
        (PlatformTargetArch, []) => Ok(Value::Str(std::env::consts::ARCH.to_owned())),
        (
            StringAt | StringConcatMany | StringScalars | StringFromScalars | BytesFromArray
            | StringEncodeUtf8 | StringDecodeUtf8 | NumericParseF64 | MathFloor | MathCeil
            | MathRound | MathTrunc | MathSqrt | MathPow | MathExp | MathLn | MathSin | MathCos
            | MathTan | MathAtan2 | PlatformTargetOs | PlatformTargetArch,
            _,
        ) => Err(nonstatic(span)),
        _ => return None,
    })
}

impl Checker<'_> {
    pub(crate) fn eval_primitive(
        &mut self,
        env: &Env,
        intrinsic: Intrinsic,
        mut args: Vec<Value>,
        span: Span,
    ) -> Eval {
        use Intrinsic::*;
        match (intrinsic, args.as_slice()) {
            (CompileErrorCode, [Value::Str(code), Value::Str(message)]) => {
                Err(Signal::CompileError {
                    code: code.parse::<Code>().unwrap_or(Code::E0832),
                    span,
                    message: message.clone(),
                })
            }
            (Panic, _) => Err(defect(span, "static evaluation panicked")),
            (Pre, [_]) => Ok(args.pop().unwrap_or(Value::Unit)),
            (KeyIn, [key, Value::Map(entries)]) => Ok(Value::Bool(
                entries.iter().any(|(stored, _)| ieee_equal(stored, key)),
            )),
            (Len | ProofLen, [Value::Array(items)]) => Ok(integer(items.len())),
            (Len | ProofLen, [Value::Map(items)]) => Ok(integer(items.len())),
            (Len | ProofLen, [Value::Str(str)]) => Ok(integer(str.chars().count())),
            (Len | ProofLen, [Value::Bytes(bytes)]) => Ok(integer(bytes.len())),
            (
                Clone,
                [
                    Value::Array(_)
                    | Value::Tuple(_)
                    | Value::Record(_)
                    | Value::Map(_)
                    | Value::Tag(_, _),
                ],
            ) => Ok(args.pop().unwrap_or(Value::Unit)),
            (Clone, [_]) => Err(Signal::Error(
                Code::E0301,
                span,
                "clone requires a clonable shared object",
            )),
            (TypeName, [Value::Type(ty)]) => Ok(Value::Str(ty.display(self.hir).to_string())),
            (Fields, [Value::Type(ty)]) => self.eval_fields(env, ty, span),
            (ReflectTupleLen, [Value::Type(ty)]) => self.eval_tuple_len(env, ty, span),
            (ReflectIsOpaque, [Value::Type(ty)]) => {
                let target = self.normalize(ty);
                match &target {
                    Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown => {
                        Err(Signal::Dependent(span))
                    }
                    Ty::Adt(adt) => Ok(Value::Bool(matches!(
                        adt.kind,
                        AdtKind::Opaque | AdtKind::OpaqueSum
                    ))),
                    _ => Ok(Value::Bool(false)),
                }
            }
            (ReflectIsOpaqueSharedObject, [Value::Type(ty)]) => {
                let target = self.normalize(ty);
                match &target {
                    Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown => {
                        Err(Signal::Dependent(span))
                    }
                    Ty::Adt(adt) if matches!(adt.kind, AdtKind::Opaque | AdtKind::OpaqueSum) => {
                        match self.is_shared_object_ty(env, &target) {
                            Some(v) => Ok(Value::Bool(v)),
                            None => Err(Signal::Dependent(span)),
                        }
                    }
                    _ => Err(Signal::Error(
                        Code::E0301,
                        span,
                        "is_opaque_shared_object requires an opaque type",
                    )),
                }
            }
            (ReflectIsLinear, [Value::Type(ty)]) => {
                let target = self.normalize(ty);
                match &target {
                    Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown => {
                        Err(Signal::Dependent(span))
                    }
                    _ => Ok(Value::Bool(self.is_must_consume_ty(env, &target))),
                }
            }
            (SumTags, [Value::Type(ty)]) => match self.normalize(ty) {
                Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown => {
                    Err(Signal::Dependent(span))
                }
                Ty::Adt(adt) => {
                    if adt.kind == AdtKind::OpaqueSum
                        && !adt.is_transparent_in(self.hir, env.effective_scope())
                    {
                        return Err(Signal::Error(
                            Code::E0308,
                            span,
                            "opaque representation is sealed",
                        ));
                    }
                    if !matches!(adt.kind, AdtKind::Sum | AdtKind::OpaqueSum) {
                        return Err(Signal::Error(
                            Code::E0301,
                            span,
                            "sum_tags requires a sum type",
                        ));
                    }
                    Ok(Value::Array(
                        self.sum_variants(&adt)
                            .into_keys()
                            .map(Value::Str)
                            .collect(),
                    ))
                }
                _ => Err(Signal::Error(
                    Code::E0301,
                    span,
                    "sum_tags requires a sum type",
                )),
            },
            (SumCases, [Value::Type(ty)]) => match self.normalize(ty) {
                Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown => {
                    Err(Signal::Dependent(span))
                }
                Ty::Adt(adt) => {
                    if adt.kind == AdtKind::OpaqueSum
                        && !adt.is_transparent_in(self.hir, env.effective_scope())
                    {
                        return Err(Signal::Error(
                            Code::E0308,
                            span,
                            "opaque representation is sealed",
                        ));
                    }
                    if !matches!(adt.kind, AdtKind::Sum | AdtKind::OpaqueSum) {
                        return Err(Signal::Error(
                            Code::E0301,
                            span,
                            "sum_cases requires a sum type",
                        ));
                    }
                    Ok(Value::Array(
                        self.sum_variants(&adt)
                            .into_iter()
                            .map(|(tag, payload)| {
                                Value::Record(std::collections::BTreeMap::from([
                                    ("arity".into(), Value::Int(BigInt::from(payload.len()))),
                                    ("tag".into(), Value::Str(tag)),
                                ]))
                            })
                            .collect(),
                    ))
                }
                _ => Err(Signal::Error(
                    Code::E0301,
                    span,
                    "sum_cases requires a sum type",
                )),
            },
            (NumericToF64, [Value::Int(value)]) => Ok(Value::F64(
                value
                    .to_f64()
                    .unwrap_or_else(|| {
                        if value.is_negative() {
                            f64::NEG_INFINITY
                        } else {
                            f64::INFINITY
                        }
                    })
                    .to_bits(),
            )),
            (NumericTrunc, [Value::F64(value)]) => {
                let value = f64::from_bits(*value);
                let integer = BigInt::from_f64(value.trunc());
                Ok(integer.map_or_else(
                    || Value::Tag("None".into(), Vec::new()),
                    |value| Value::Tag("Some".into(), vec![Value::Int(value)]),
                ))
            }
            _ => Err(nonstatic(span)),
        }
    }

    pub(super) fn eval_metadata(
        &mut self,
        env: &mut Env,
        path: &syntax::Path,
        args: &[Value],
        span: Span,
    ) -> Eval {
        let Some(member) = path.segments.last() else {
            return Err(nonstatic(span));
        };
        let Some(Value::Type(target)) = args.first() else {
            return Err(Signal::Error(
                Code::E0306,
                span,
                "metadata query requires a type value",
            ));
        };
        let (key, attr_arg) = match (member.name.value.as_str(), args) {
            ("type_attrs", [_, Value::Type(attr)]) => (None, attr),
            ("field_attrs" | "sum_attrs", [_, Value::Str(key), Value::Type(attr)]) => {
                (Some(key.as_str()), attr)
            }
            _ => return Err(nonstatic(span)),
        };
        let attribute = self.normalize(attr_arg);
        let Some((local, expressions)) =
            self.metadata_source(env, target, &member.name.value, key, span)?
        else {
            return Ok(Value::Array(Vec::new()));
        };
        let values = expressions
            .into_iter()
            .filter_map(|expression| self.metadata(&local, expression))
            .filter_map(|(ty, value)| (ty == attribute).then_some(value))
            .collect();
        Ok(Value::Array(values))
    }

    fn metadata_source(
        &mut self,
        env: &Env,
        target: &Ty,
        operation: &str,
        key: Option<&str>,
        span: Span,
    ) -> Eval<Option<(Env, Vec<ExprId>)>> {
        let Ty::Adt(adt) = target else {
            return match (operation, target, key) {
                ("type_attrs", _, _) => Ok(None),
                ("field_attrs", Ty::Record(fields, _), Some(key)) if fields.contains_key(key) => {
                    Ok(None)
                }
                _ => Err(Signal::Error(
                    Code::E0323,
                    span,
                    "invalid metadata coordinate",
                )),
            };
        };
        let def = self.hir.definition(adt.definition);
        let Some(stmt) = def.stmt else {
            return Ok(None);
        };
        let local = self.instantiate_adt(adt);
        let node = self.ast(local.ctx.file).stmt(stmt);
        let Some(key) = key else {
            return Ok(Some((local, node.value.attrs.clone())));
        };
        if matches!(adt.kind, AdtKind::Opaque | AdtKind::OpaqueSum)
            && !adt.is_transparent_in(self.hir, env.effective_scope())
        {
            return Err(Signal::Error(
                Code::E0308,
                span,
                "opaque representation is sealed",
            ));
        }
        if let StmtKind::Type(declaration) = &node.value.kind {
            match (&declaration.definition, operation) {
                (TypeDefinition::Data(rep), "field_attrs") => {
                    let ast = self.ast(local.ctx.file);
                    let peeled = lang_hir::Program::peel_refined_ty(ast, *rep);
                    if let Type::Record { fields, .. } = &ast.ty(peeled).value
                        && let Some(field) = fields.iter().find(|field| field.name.value == key)
                    {
                        return Ok(Some((local, field.attrs.clone())));
                    }
                }
                (TypeDefinition::Sum(_), "sum_attrs") => {
                    if let Some(source) = self.variant_metadata(adt, key, &mut Default::default()) {
                        return Ok(Some(source));
                    }
                }
                _ => {}
            }
        }
        Err(Signal::Error(
            Code::E0323,
            span,
            "invalid metadata coordinate",
        ))
    }

    fn variant_metadata(
        &mut self,
        adt: &Adt,
        tag: &str,
        visited: &mut std::collections::HashSet<DefinitionId>,
    ) -> Option<(Env, Vec<ExprId>)> {
        if !visited.insert(adt.definition) {
            return None;
        }
        let mut local = self.instantiate_adt(adt);
        let definition = self.hir.definition(adt.definition);
        let StmtKind::Type(declaration) =
            &self.ast(local.ctx.file).stmt(definition.stmt?).value.kind
        else {
            return None;
        };
        let TypeDefinition::Sum(variants) = &declaration.definition else {
            return None;
        };
        for variant in variants {
            match variant {
                Variant::Constructor { name, attrs, .. } if name.value == tag => {
                    return Some((local, attrs.clone()));
                }
                Variant::Spread(ty) => {
                    if let Ty::Adt(subset) = self.type_expr(&mut local, *ty)
                        && let Some(found) = self.variant_metadata(&subset, tag, visited)
                    {
                        return Some(found);
                    }
                }
                _ => {}
            }
        }
        None
    }

    fn unwrap_accessible_target(&mut self, env: &Env, ty: &Ty, span: Span) -> Eval<(Ty, Ty)> {
        let original = self.normalize(ty);
        let mut cur = original.clone();
        while let Ty::Adt(adt) = &cur {
            if matches!(adt.kind, AdtKind::Opaque | AdtKind::OpaqueSum)
                && !adt.is_transparent_in(self.hir, env.effective_scope())
            {
                return Err(Signal::Error(
                    Code::E0308,
                    span,
                    "opaque representation is sealed",
                ));
            }
            if !matches!(adt.kind, AdtKind::Nominal | AdtKind::Opaque) {
                break;
            }
            if self.hir.unit_constructor(adt.definition) {
                cur = Ty::Unit;
                break;
            }
            let Some(rep) = self.representation(env, adt) else {
                break;
            };
            cur = self.normalize(&rep);
        }
        Ok((original, cur))
    }

    fn eval_fields(&mut self, env: &Env, ty: &Ty, span: Span) -> Eval {
        let field_record = |key: Value, mode: crate::MemberMode, has_default: bool| {
            let slot = Value::Tag(if mode.variable { "Var" } else { "Let" }.into(), Vec::new());
            let access = Value::Tag(
                match mode.mode {
                    syntax::Mode::Ref => "Ref",
                    syntax::Mode::Mut => "Mut",
                    syntax::Mode::Shared => "SharedMut",
                    _ => "Immut",
                }
                .into(),
                Vec::new(),
            );
            let mut map = std::collections::BTreeMap::new();
            map.insert("key".into(), key);
            map.insert("slot".into(), slot);
            map.insert("access".into(), access);
            map.insert("has_default".into(), Value::Bool(has_default));
            Value::Record(map)
        };
        let (original, cur) = self.unwrap_accessible_target(env, ty, span)?;
        let defaults = self.record_defaults(&Some(original));
        match &cur {
            Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown => {
                Err(Signal::Dependent(span))
            }
            Ty::Record(fields, _) => Ok(Value::Array(
                fields
                    .iter()
                    .map(|(key, member)| {
                        field_record(Value::Str(key.clone()), member.mode, defaults.contains(key))
                    })
                    .collect(),
            )),
            _ => Err(Signal::Error(
                Code::E0358,
                span,
                "fields requires an accessible record type",
            )),
        }
    }

    fn eval_tuple_len(&mut self, env: &Env, ty: &Ty, span: Span) -> Eval {
        let (_, cur) = self.unwrap_accessible_target(env, ty, span)?;
        match &cur {
            Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown => {
                Err(Signal::Dependent(span))
            }
            Ty::Tuple(items) => Ok(integer(items.len())),
            Ty::Unit => Ok(integer(0)),
            _ => Err(Signal::Error(
                Code::E0358,
                span,
                "tuple_len requires an accessible tuple type",
            )),
        }
    }

    pub(super) fn eval_default_value(
        &mut self,
        env: &mut Env,
        args: &[Value],
        span: Span,
        fuel: &mut Budget,
    ) -> Eval {
        fn contains_non_meta(value: &Value) -> bool {
            match value {
                Value::Closure { .. } | Value::Type(_) => true,
                Value::Tuple(items) | Value::Array(items) | Value::Tag(_, items) => {
                    items.iter().any(contains_non_meta)
                }
                Value::Record(fields) => fields.values().any(contains_non_meta),
                Value::Map(entries) => entries
                    .iter()
                    .any(|(k, v)| contains_non_meta(k) || contains_non_meta(v)),
                _ => false,
            }
        }
        let [Value::Type(target), Value::Str(key)] = args else {
            return Err(nonstatic(span));
        };
        let norm = self.normalize(target);
        let Ty::Adt(adt) = &norm else {
            return Err(Signal::Error(
                Code::E0358,
                span,
                "default_value requires an accessible nominal record type",
            ));
        };
        if matches!(adt.kind, AdtKind::Opaque | AdtKind::OpaqueSum)
            && !adt.is_transparent_in(self.hir, env.effective_scope())
        {
            return Err(Signal::Error(
                Code::E0308,
                span,
                "opaque representation is sealed",
            ));
        }
        let def = self.hir.definition(adt.definition);
        let Some(stmt) = def.stmt else {
            return Ok(none());
        };
        let mut local = self.instantiate_adt(adt);
        local.ctx.phase = Phase::MetaValue;
        let default_expr = match &self.ast(local.ctx.file).stmt(stmt).value.kind {
            StmtKind::Type(declaration) => match &declaration.definition {
                TypeDefinition::Data(rep) => {
                    let ast = self.ast(local.ctx.file);
                    let peeled = lang_hir::Program::peel_refined_ty(ast, *rep);
                    if let Type::Record { fields, .. } = &ast.ty(peeled).value {
                        let Some(field) = fields.iter().find(|f| f.name.value == *key) else {
                            return Err(Signal::Error(
                                Code::E0323,
                                span,
                                "unknown record field key",
                            ));
                        };
                        field.default
                    } else {
                        return Err(Signal::Error(
                            Code::E0358,
                            span,
                            "default_value requires an accessible nominal record type",
                        ));
                    }
                }
                _ => {
                    return Err(Signal::Error(
                        Code::E0358,
                        span,
                        "default_value requires an accessible nominal record type",
                    ));
                }
            },
            _ => return Ok(none()),
        };
        let Some(default_expr) = default_expr else {
            return Ok(none());
        };
        let val = self.evaluate(&mut local, &mut Frame::default(), default_expr, fuel)?;
        if contains_non_meta(&val) {
            return Err(Signal::Error(
                Code::E0816,
                span,
                "default value cannot be exported from static evaluation",
            ));
        }
        Ok(Value::Tag("Some".into(), vec![val]))
    }
}
