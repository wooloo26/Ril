use std::{
    collections::{HashMap, HashSet},
    fmt,
};

use lang_hir::{DefinitionId, Program};
use lang_syntax::syntax::Mode;

use crate::{
    BoundExpr, FloatBound, GenericValue, MemberMode, Ty, TypeRefinement, Value, ValueUnionMember,
    render, render_preview,
};

pub struct Display<'a> {
    pub(crate) ty: &'a Ty,
    pub(crate) hir: &'a Program,
    pub(crate) qualified: bool,
}

/// Only qualify colliding declarations. The ordinary display and the fully
/// qualified names used by interfaces remain independent of diagnostics.
pub(crate) fn mismatch_types(hir: &Program, expected: &Ty, actual: &Ty) -> (String, String) {
    let mut groups = HashMap::<&str, HashSet<DefinitionId>>::new();
    for ty in [expected, actual] {
        crate::subst::visit_ty(ty, &mut |part| {
            if let Ty::Adt(adt) = part {
                let name = &hir.definition(adt.definition).name.value;
                groups.entry(name).or_default().insert(adt.definition);
            }
            true
        });
    }
    let mut names = HashMap::new();
    for definitions in groups.values().filter(|definitions| definitions.len() > 1) {
        let paths: Vec<_> = definitions
            .iter()
            .map(|&id| (id, hir.diagnostic_type_path(id)))
            .collect();
        for (id, path) in &paths {
            let distinct = (0..path.len())
                .rev()
                .filter_map(|start| path.get(start..))
                .find(|suffix| {
                    paths
                        .iter()
                        .all(|(other, candidate)| other == id || !candidate.ends_with(suffix))
                });
            let name = if let Some(suffix) = distinct {
                suffix.join("::")
            } else {
                // Local declarations in distinct functions can share a module path.
                let span = hir.definition(*id).name.span;
                let file = hir.file(span.file);
                let mut name = hir.export_name(*id);
                if let Some(location) = file.source().location(span.start) {
                    name.push_str(&format!(" at {}:{}", location.line, location.column));
                }
                name
            };
            names.insert(*id, name);
        }
    }
    let render = |ty: &Ty| {
        fmt::from_fn(|formatter| ty.display(hir).format_with_names(formatter, Some(&names)))
            .to_string()
    };
    (render(expected), render(actual))
}

impl fmt::Display for Display<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.format_with_names(f, None)
    }
}

impl Display<'_> {
    fn format_with_names(
        &self,
        f: &mut fmt::Formatter<'_>,
        names: Option<&HashMap<DefinitionId, String>>,
    ) -> fmt::Result {
        let show = |ty| {
            let nested = Display {
                ty,
                hir: self.hir,
                qualified: self.qualified,
            };
            fmt::from_fn(move |formatter| nested.format_with_names(formatter, names))
        };
        match self.ty {
            Ty::Unit => f.write_str("()"),
            Ty::Bool => f.write_str("bool"),
            Ty::Int => f.write_str("int"),
            Ty::F32 => f.write_str("f32"),
            Ty::F64 => f.write_str("f64"),
            Ty::Str => f.write_str("str"),
            Ty::Bytes => f.write_str("bytes"),
            Ty::Never => f.write_str("never"),
            Ty::Infer(_) | Ty::Unknown => f.write_str("_"),
            Ty::Param(id) => f.write_str(&self.hir.definition(*id).name.value),
            Ty::Computed(block) => {
                f.write_str("{ ")?;
                for (idx, &id) in block.inputs.values().enumerate() {
                    if idx > 0 {
                        f.write_str(", ")?;
                    }
                    f.write_str(&self.hir.definition(id).name.value)?;
                }
                f.write_str(" -> type }")
            }
            Ty::Projection(base, key) => write!(
                f,
                "{}.({})",
                show(base),
                self.hir.definition(*key).name.value
            ),
            Ty::Adt(adt) => {
                if let Some(inner) = self.ty.as_option(self.hir) {
                    return write!(f, "?{}", show(inner));
                }
                if let Some((ok, err)) = self.ty.as_result(self.hir) {
                    return write!(f, "!<{}, {}>", show(ok), show(err));
                }
                if let Some(name) = names.and_then(|map| map.get(&adt.definition)) {
                    f.write_str(name)?;
                } else if self.qualified {
                    f.write_str(&self.hir.export_name(adt.definition))?;
                } else {
                    f.write_str(&self.hir.definition(adt.definition).name.value)?;
                }
                if !adt.arguments.is_empty() {
                    f.write_str("<")?;
                    for (index, arg) in adt.arguments.iter().enumerate() {
                        comma(f, index)?;
                        match arg {
                            GenericValue::Type(ty) => write!(f, "{}", show(ty))?,
                            GenericValue::Data(value) => f.write_str(&render_preview(value))?,
                            GenericValue::Effects(row) => {
                                let mut parts = Vec::new();
                                for eff in &row.concrete {
                                    parts.push(format!("@{eff}"));
                                }
                                for var in &row.vars {
                                    parts
                                        .push(format!("@{}", self.hir.definition(*var).name.value));
                                }
                                if row.open {
                                    parts.push("@..".into());
                                }
                                if parts.is_empty() {
                                    f.write_str("@")?;
                                } else {
                                    f.write_str(&parts.join(" "))?;
                                }
                            }
                        }
                    }
                    f.write_str(">")?;
                }
                Ok(())
            }
            Ty::Tuple(items) => {
                f.write_str("(")?;
                for (index, member) in items.iter().enumerate() {
                    comma(f, index)?;
                    member_mode(f, member.mode)?;
                    write!(f, "{}", show(&member.ty))?;
                }
                f.write_str(")")
            }
            Ty::Record(items, open) => {
                f.write_str(".{ ")?;
                for (index, (name, member)) in items.iter().enumerate() {
                    comma(f, index)?;
                    member_mode(f, member.mode)?;
                    write!(f, "{name}: {}", show(&member.ty))?;
                }
                if *open {
                    comma(f, items.len())?;
                    f.write_str("..")?;
                }
                f.write_str(" }")
            }
            Ty::Array(member) => {
                write!(f, "[{}]{}", mode_name(member.mode), show(&member.ty))
            }
            Ty::Map(key, member) => {
                write!(f, "[{}: ", show(key))?;
                member_mode(f, member.mode)?;
                write!(f, "{}]", show(&member.ty))
            }
            Ty::Set(elem) => write!(f, "Set<{}>", show(elem)),
            Ty::Callable(call) => {
                if call.is_with {
                    f.write_str("with fn(")?;
                } else if call.is_linear {
                    f.write_str("linear fn(")?;
                } else {
                    f.write_str("fn(")?;
                }
                for (index, p) in call.parameters.iter().enumerate() {
                    comma(f, index)?;
                    member_mode(
                        f,
                        MemberMode {
                            mode: p.mode,
                            variable: false,
                        },
                    )?;
                    if let Some(label) = &p.label {
                        write!(f, "{label}: ")?;
                    }
                    write!(f, "{}", show(&p.ty))?;
                }
                f.write_str(")")?;
                for effect in &call.effects {
                    write!(f, " @{effect}")?;
                }
                for &var in &call.effect_vars {
                    write!(f, " @{}", self.hir.definition(var).name.value)?;
                }
                if call.open_effects && call.open_state {
                    f.write_str(" @&")?;
                } else if call.open_effects {
                    f.write_str(" @..")?;
                }
                if !call.with_effects.is_empty() || !call.with_effect_vars.is_empty() {
                    f.write_str(" @with(")?;
                    let mut first = true;
                    for eff in &call.with_effects {
                        if !first {
                            f.write_str(", ")?;
                        }
                        first = false;
                        f.write_str(eff)?;
                    }
                    for &var in &call.with_effect_vars {
                        if !first {
                            f.write_str(", ")?;
                        }
                        first = false;
                        f.write_str(&self.hir.definition(var).name.value)?;
                    }
                    f.write_str(")")?;
                }
                if call.has_any_forbid() {
                    f.write_str(" @no(")?;
                    if call.forbid_all_effects {
                        f.write_str("all")?;
                    } else {
                        let mut first = true;
                        let mut effs = call.forbid_effects.clone();
                        effs.sort();
                        effs.dedup();
                        for eff in &effs {
                            if !first {
                                f.write_str(", ")?;
                            }
                            first = false;
                            f.write_str(eff)?;
                        }
                        let mut ordered = call.forbid_behaviors.clone();
                        ordered.sort();
                        ordered.dedup();
                        for b in &ordered {
                            if !first {
                                f.write_str(", ")?;
                            }
                            first = false;
                            f.write_str(b.as_str())?;
                        }
                    }
                    f.write_str(")")?;
                }
                if call.open_state && !call.open_effects {
                    f.write_str(" &..")?;
                }
                for state in &call.state {
                    write!(f, " &{state}")?;
                }
                f.write_str(" -> ")?;
                if call.result_mode == Mode::New && !call.return_contained.is_empty() {
                    f.write_str("new(")?;
                    for (i, b) in call.return_contained.iter().enumerate() {
                        if i > 0 {
                            f.write_str(", ")?;
                        }
                        write!(f, "{b}")?;
                    }
                    f.write_str(") ")?;
                } else {
                    member_mode(
                        f,
                        MemberMode {
                            mode: call.result_mode,
                            variable: false,
                        },
                    )?;
                }
                write!(f, "{}", show(&call.result))
            }
            Ty::TypeFn { params, result } => {
                f.write_str("type fn(")?;
                for (index, p) in params.iter().enumerate() {
                    comma(f, index)?;
                    write!(f, "{}", show(p))?;
                }
                write!(f, ") -> {}", show(result))
            }
            Ty::TypeValue(Some(ty)) => write!(f, "type<{}>", show(ty)),
            Ty::TypeValue(None) => f.write_str("type"),
            Ty::Fragment(kind, arguments) => {
                use lang_syntax::macro_syntax::{FragmentKind, MacroPosition};
                match kind {
                    FragmentKind::Expression => f.write_str("quote"),
                    FragmentKind::View => f.write_str("expression view"),
                    FragmentKind::Position(MacroPosition::MatchArms) => f.write_str("Macro::Arms"),
                    FragmentKind::Position(position) => write!(f, "Macro::{position:?}"),
                }?;
                if !arguments.is_empty() {
                    f.write_str("<")?;
                    for (index, argument) in arguments.iter().enumerate() {
                        comma(f, index)?;
                        write!(f, "{}", show(argument))?;
                    }
                    f.write_str(">")?;
                }
                Ok(())
            }
            Ty::SumSpec(_) => f.write_str("sum { ... }"),
            Ty::Entity(_) => f.write_str("Entity"),
            Ty::Domain(members) => {
                for (index, member) in members.iter().enumerate() {
                    if index != 0 {
                        f.write_str(" | ")?;
                    }
                    write!(f, "{}", show(member))?;
                }
                Ok(())
            }
            Ty::Literal(v) => write!(f, "{}", render_preview(v)),
            Ty::Refined(base, refs) => {
                let fmt_bound = |b: &BoundExpr| -> String {
                    match b {
                        BoundExpr::Const(c) => c.to_string(),
                        BoundExpr::Place(p, off) => {
                            let s = p.format_with(&self.hir.definition(p.root).name.value);
                            if *off > 0 {
                                format!("{s} + {off}")
                            } else if *off < 0 {
                                format!("{s} - {}", off.unsigned_abs())
                            } else {
                                s
                            }
                        }
                        BoundExpr::Len(p, off) => {
                            let name = &self.hir.definition(p.root).name.value;
                            if *off > 0 {
                                format!("Len<{name}> + {off}")
                            } else if *off < 0 {
                                format!("Len<{name}> - {}", off.unsigned_abs())
                            } else {
                                format!("Len<{name}>")
                            }
                        }
                        BoundExpr::EntryVal(p, _) => {
                            format!("Pre<{}>", self.hir.definition(p.root).name.value)
                        }
                        BoundExpr::EntryLen(p, _) => {
                            format!("Len<Pre<{}>>", self.hir.definition(p.root).name.value)
                        }
                        BoundExpr::SelfField(name, off) => {
                            if *off > 0 {
                                format!("{name} + {off}")
                            } else if *off < 0 {
                                format!("{name} - {}", off.unsigned_abs())
                            } else {
                                name.clone()
                            }
                        }
                        BoundExpr::SelfFieldLen(name, off) => {
                            if *off > 0 {
                                format!("Len<{name}> + {off}")
                            } else if *off < 0 {
                                format!("Len<{name}> - {}", off.unsigned_abs())
                            } else {
                                format!("Len<{name}>")
                            }
                        }
                        BoundExpr::Expr(..) => "...".to_owned(),
                    }
                };
                if let [TypeRefinement::IntRange { lo, hi, inclusive }] = refs.as_slice() {
                    if let Some(l) = lo {
                        write!(f, "{}", fmt_bound(l))?;
                    }
                    f.write_str(if *inclusive { "..=" } else { ".." })?;
                    if let Some(h) = hi {
                        write!(f, "{}", fmt_bound(h))?;
                    }
                    return Ok(());
                }
                if let [TypeRefinement::FloatRange { lo, hi, inclusive }] = refs.as_slice() {
                    let fmt_fb = |b: &FloatBound| -> String {
                        match b {
                            FloatBound::Const(bits) => render(&Value::F64(*bits)),
                            FloatBound::Place(p) => {
                                p.format_with(&self.hir.definition(p.root).name.value)
                            }
                            FloatBound::Expr(..) => "...".to_owned(),
                        }
                    };
                    if let Some(l) = lo {
                        write!(f, "{}", fmt_fb(l))?;
                    }
                    f.write_str(if *inclusive { "..=" } else { ".." })?;
                    if let Some(h) = hi {
                        write!(f, "{}", fmt_fb(h))?;
                    }
                    return Ok(());
                }
                if let [TypeRefinement::ValueUnion(members)] = refs.as_slice() {
                    for (idx, m) in members.iter().enumerate() {
                        if idx > 0 {
                            f.write_str(" | ")?;
                        }
                        match m {
                            ValueUnionMember::Literal(v) => write!(f, "{}", render_preview(v))?,
                            ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                if let Some(l) = lo {
                                    write!(f, "{}", fmt_bound(l))?;
                                }
                                f.write_str(if *inclusive { "..=" } else { ".." })?;
                                if let Some(h) = hi {
                                    write!(f, "{}", fmt_bound(h))?;
                                }
                            }
                        }
                    }
                    return Ok(());
                }
                if let [TypeRefinement::ArrayLen { lo, hi, inclusive }] = refs.as_slice()
                    && let Ty::Array(member) = base.as_ref()
                {
                    f.write_str("[")?;
                    let mode_s = mode_name(member.mode);
                    if !mode_s.is_empty() {
                        write!(f, "{mode_s}; ")?;
                    }
                    if lo == hi
                        && *inclusive
                        && let Some(exact) = lo
                    {
                        write!(f, "{}", fmt_bound(exact))?;
                    } else {
                        if let Some(l) = lo {
                            write!(f, "{}", fmt_bound(l))?;
                        }
                        f.write_str(if *inclusive { "..=" } else { ".." })?;
                        if let Some(h) = hi {
                            write!(f, "{}", fmt_bound(h))?;
                        }
                    }
                    return write!(f, "]{}", show(&member.ty));
                }
                if let [TypeRefinement::SingletonExpr(b)] = refs.as_slice() {
                    return write!(f, "{}", fmt_bound(b));
                }
                write!(f, "{}", show(base))
            }
        }
    }
}

fn comma(f: &mut fmt::Formatter<'_>, index: usize) -> fmt::Result {
    if index != 0 {
        f.write_str(", ")?;
    }
    Ok(())
}

fn member_mode(f: &mut fmt::Formatter<'_>, mode: MemberMode) -> fmt::Result {
    let name = mode_name(mode);
    if !name.is_empty() {
        write!(f, "{name} ")?;
    }
    Ok(())
}

pub(crate) fn mode_name(mode: MemberMode) -> &'static str {
    match (mode.variable, mode.mode) {
        (false, Mode::Plain) => "",
        (false, Mode::Ref) => "ref",
        (false, Mode::Mut) => "mut",
        (false, Mode::Shared) => "^mut",
        (false, Mode::New) => "new",
        (false, Mode::Via) => "via",
        (true, Mode::Ref) => "var ref",
        (true, Mode::Mut) => "var mut",
        (true, Mode::Shared) => "var ^mut",
        (true, _) => "var",
    }
}
