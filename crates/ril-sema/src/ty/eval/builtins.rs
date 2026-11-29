use num_bigint::BigInt;
use num_traits::{FromPrimitive, Signed, ToPrimitive};
use ril_hir::{DefinitionId, Intrinsic};
use ril_source::{diag::Code, span::Span};
use ril_syntax::syntax::{self, ExprId, StmtKind, Type, TypeDefinition, Variant};

use super::{Eval, Signal, defect, integer, none, nonstatic};
use crate::ty::{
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
            .and_then(|index| text.chars().nth(index))
            .map(|scalar| Value::Int(u32::from(scalar).into()))
            .ok_or_else(|| defect(span, "static String::scalar_at index is out of bounds")),
        (StringConcatMany, [Value::Array(items)]) => {
            let mut out = String::new();
            for item in items {
                let Value::Str(part) = item else {
                    return Some(Err(defect(
                        span,
                        "static String::concat_many requires []str",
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
    pub(super) fn eval_primitive(
        &mut self,
        env: &Env,
        name: &str,
        mut args: Vec<Value>,
        span: Span,
    ) -> Eval {
        match (name, args.as_slice()) {
            ("compile_error_code", [Value::Str(code), Value::Str(message)]) => {
                Err(Signal::CompileError {
                    code: code.parse::<Code>().unwrap_or(Code::E0832),
                    span,
                    message: message.clone(),
                })
            }
            ("panic", _) => Err(defect(span, "static evaluation panicked")),
            ("has_key", [Value::Map(entries), key]) => Ok(Value::Bool(
                entries.iter().any(|(stored, _)| ieee_equal(stored, key)),
            )),
            ("len", [Value::Array(items)]) => Ok(integer(items.len())),
            ("len", [Value::Map(items)]) => Ok(integer(items.len())),
            ("len", [Value::Str(str)]) => Ok(integer(str.chars().count())),
            ("len", [Value::Bytes(bytes)]) => Ok(integer(bytes.len())),
            (
                "clone",
                [
                    Value::Array(_)
                    | Value::Tuple(_)
                    | Value::Record(_)
                    | Value::Map(_)
                    | Value::Tag(_, _),
                ],
            ) => Ok(args.pop().unwrap_or(Value::Unit)),
            ("clone", [_]) => Err(Signal::Error(
                Code::E0301,
                span,
                "clone requires a clonable shared object",
            )),
            ("inner", [_]) => Ok(args.pop().unwrap_or(Value::Unit)),
            ("type_name", [Value::Type(ty)]) => Ok(Value::Str(ty.display(self.hir).to_string())),
            ("fields", [Value::Type(ty)]) => self.eval_coords(env, ty, span),
            ("raw_type_kind", [Value::Type(ty)]) => {
                let target = self.normalize(ty);
                let variant = match &target {
                    Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown => {
                        return Err(Signal::Dependent(span));
                    }
                    Ty::Unit | Ty::Bool | Ty::Int | Ty::F64 | Ty::Str | Ty::Bytes | Ty::Never => {
                        "Value"
                    }
                    Ty::Record(..) => "Record",
                    Ty::Tuple(_) => "Tuple",
                    Ty::Array(_) => "Array",
                    Ty::Map(..) => "Map",
                    Ty::Callable(c) if c.is_ctl => "Ctl",
                    Ty::Callable(_) => "Fn",
                    Ty::Draft(_) => "Derived",
                    Ty::Range => "Range",
                    Ty::TypeValue(_) | Ty::Domain(_) | Ty::Mode => "Meta",
                    Ty::Adt(adt) => match adt.kind {
                        AdtKind::Sum => "Sum",
                        AdtKind::OpaqueSum => "OpaqueSum",
                        AdtKind::Nominal => "Nominal",
                        AdtKind::Opaque => {
                            let underlying = self.unwrap_wrapper(env, &target);
                            match &underlying {
                                Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown => {
                                    return Err(Signal::Dependent(span));
                                }
                                Ty::Tuple(_) | Ty::Record(..) | Ty::Array(_) | Ty::Map(..) => {
                                    "OpaqueShared"
                                }
                                Ty::Adt(inner)
                                    if matches!(inner.kind, AdtKind::Sum | AdtKind::OpaqueSum) =>
                                {
                                    "OpaqueShared"
                                }
                                Ty::Unit
                                | Ty::Bool
                                | Ty::Int
                                | Ty::F64
                                | Ty::Str
                                | Ty::Bytes
                                | Ty::Never => "OpaqueValue",
                                _ => "Opaque",
                            }
                        }
                    },
                };
                Ok(Value::Tag(variant.into(), Vec::new()))
            }
            ("sum_tags", [Value::Type(ty)]) => match self.normalize(ty) {
                Ty::Adt(adt) => {
                    if adt.kind == AdtKind::OpaqueSum && adt.defining_scope != env.scope {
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
                    let def = self.hir.definition(adt.definition);
                    let extensible = def.stmt.is_some_and(|item| {
                        matches!(
                            &self.ast(def.name.span.file).stmt(item).value.kind,
                            StmtKind::Type(decl)
                                if matches!(&decl.definition, TypeDefinition::Sum(vs)
                                    if vs.iter().any(|v| matches!(v, Variant::Extensible)))
                        )
                    });
                    if extensible && !self.hir.same_package(def.scope, env.scope) {
                        return Err(Signal::Error(
                            Code::E0308,
                            span,
                            "extensible sum variants are sealed outside their defining package",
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
            ("has_default", [Value::Type(ty), Value::Str(field)]) => {
                let target = self.normalize(ty);
                if let Ty::Adt(adt) = &target
                    && matches!(adt.kind, AdtKind::Opaque | AdtKind::OpaqueSum)
                    && adt.defining_scope != env.scope
                {
                    return Err(Signal::Error(
                        Code::E0308,
                        span,
                        "opaque representation is sealed",
                    ));
                }
                let fields_ok = match &target {
                    Ty::Record(fields, _) => fields.contains_key(field),
                    Ty::Adt(adt) => match self.representation(env, adt) {
                        Some(Ty::Record(fields, _)) => fields.contains_key(field),
                        _ => {
                            return Err(Signal::Error(
                                Code::E0358,
                                span,
                                "Reflect::has_default requires a record type",
                            ));
                        }
                    },
                    _ => {
                        return Err(Signal::Error(
                            Code::E0358,
                            span,
                            "Reflect::has_default requires a record type",
                        ));
                    }
                };
                if !fields_ok {
                    return Err(Signal::Error(
                        Code::E0323,
                        span,
                        "invalid field key for Reflect::has_default",
                    ));
                }
                Ok(Value::Bool(
                    self.record_defaults(&Some(target)).contains(field),
                ))
            }
            ("to_f64", [Value::Int(value)]) => Ok(Value::F64(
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
            ("to_int_trunc", [Value::F64(value)]) => {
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
            ("attrs", [_, Value::Type(attr)]) => (None, attr),
            ("field_attrs" | "variant_attrs", [_, Value::Str(key), Value::Type(attr)]) => {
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
                ("attrs", _, _) => Ok(None),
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
        let node = self.ast(local.file).stmt(stmt);
        let Some(key) = key else {
            return Ok(Some((local, node.value.attrs.clone())));
        };
        if matches!(adt.kind, AdtKind::Opaque | AdtKind::OpaqueSum)
            && adt.defining_scope != env.scope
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
                    if let Type::Record { fields, .. } = &self.ast(local.file).ty(*rep).value
                        && let Some(field) = fields.iter().find(|field| field.name.value == key)
                    {
                        return Ok(Some((local, field.attrs.clone())));
                    }
                }
                (TypeDefinition::Sum(_), "variant_attrs") => {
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
        let StmtKind::Type(declaration) = &self.ast(local.file).stmt(definition.stmt?).value.kind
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

    fn eval_coords(&mut self, env: &Env, ty: &Ty, span: Span) -> Eval {
        let rep;
        let ty = if let Ty::Adt(adt) = ty {
            if matches!(adt.kind, AdtKind::Opaque | AdtKind::OpaqueSum)
                && adt.defining_scope != env.effective_scope()
            {
                return Err(Signal::Error(
                    Code::E0308,
                    span,
                    "opaque representation is sealed",
                ));
            }
            rep = self.representation(env, adt);
            rep.as_ref().unwrap_or(ty)
        } else {
            ty
        };
        let entries = match ty {
            Ty::Record(fields, _) => fields
                .iter()
                .map(|(key, member)| {
                    Value::Tuple(vec![Value::Mode(member.mode), Value::Str(key.clone())])
                })
                .collect(),
            Ty::Tuple(items) => items
                .iter()
                .enumerate()
                .map(|(position, member)| {
                    Value::Tuple(vec![Value::Mode(member.mode), integer(position)])
                })
                .collect(),
            Ty::Unit => Vec::new(),
            _ => {
                return Err(Signal::Error(
                    Code::E0358,
                    span,
                    "fields requires a record or tuple",
                ));
            }
        };
        Ok(Value::Array(entries))
    }
}
