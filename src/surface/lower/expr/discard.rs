//! A linear value's module keeps its obligation (core.md R-Linear clause 3, surface.md §11
//! "Linear types"): outside the module declaring a `linear` struct or enum, no `discard`
//! abandons a value of it, and no by-value pattern takes apart a `linear` struct with a
//! private field, whose `..` would drop that field. Core W has no modules, so elaboration
//! judges both, as it does field visibility (`S-Name`).

use std::rc::Rc;

use super::BodyLowerer;
use crate::surface::SRule;
use crate::surface::lower::env::{Env, subst_for};
use crate::surface::lower::ity::{ITy, subst_ty_to_ity};
use crate::surface::lower::pattern::Pat;
use crate::syntax::{Destr, FileId, Span, Ty, TypeParam};

/// What a discarded value may hold that its module may not abandon.
enum Abandoned {
    /// A struct or enum declared `linear` in another module, by Core W name, with that module.
    Foreign(String, FileId),
    /// A type parameter bounded `linear`: any linear type, another module's included.
    Param(String),
}

impl BodyLowerer<'_> {
    /// `S-Name` at `span` when `discard name`, of a local of type `ty`, abandons what only
    /// another module may: a value of a struct or enum declared `linear` there, the value itself
    /// or one its fields or payloads hold by value at their instance, or a value of a type
    /// parameter bounded `linear`. A borrow, pointer, box, counted cell or region owner holds
    /// nothing for this walk: R-Linear clause 5 refuses a `discard` abandoning the last three,
    /// and a storage block `Mem` or another built-in type is no module's (clause 8); an array or
    /// mutex is walked into.
    pub(super) fn check_discard_scope(&mut self, ty: &Ty, name: &str, span: Span) {
        let Some(what) = self.abandoned(ty, span.file, &mut Vec::new()) else {
            return;
        };
        let held = |shown: &str| match ty {
            Ty::Named(n, ..) if n.as_str() == shown => format!("`{name}: {ty}`"),
            Ty::Param(p) if p == shown => format!("`{name}: {ty}`"),
            _ => format!("the `{shown}` that `{name}: {ty}` may hold"),
        };
        let msg = match what {
            Abandoned::Foreign(core, file) => {
                let module = self.env.scope.module_display(file);
                format!(
                    "`discard` abandons {}, which only module `{module}`, declaring it, may \
                     discard (R-Linear clause 3); {}",
                    held(&core),
                    consumers(self.env, &core)
                )
            }
            Abandoned::Param(p) => format!(
                "`discard` abandons {}, and `{p}` may be any linear type, which only the module \
                 declaring it may discard (R-Linear clause 3): hand the value on, or take a \
                 consumer `fn({p})` from the caller",
                held(&p)
            ),
        };
        self.err(SRule::Name, span, msg);
    }

    fn abandoned(&self, ty: &Ty, from: FileId, open: &mut Vec<Ty>) -> Option<Abandoned> {
        match ty {
            Ty::Param(p) => self.linear_param(p).then(|| Abandoned::Param(p.clone())),
            Ty::Named(n, None, args) if args.is_empty() && self.linear_param(n.as_str()) => {
                Some(Abandoned::Param(n.as_str().to_string()))
            }
            // Built-ins holding their payload by value, as the checker's `discard_loses` reads
            // them: a discarded array or mutex abandons what it holds.
            Ty::Array(_, t) | Ty::Mutex(t) => self.abandoned(t, from, open),
            Ty::Named(n, _, args) => {
                if open.contains(ty) {
                    return None;
                }
                let n = n.as_str();
                let decls = &self.env.decls;
                let (destr, tparams, held): (Destr, &[TypeParam], Vec<&Ty>) =
                    if let Some(d) = decls.struct_decl(n) {
                        (
                            d.destr,
                            &d.tparams,
                            d.fields.iter().map(|f| &f.ty).collect(),
                        )
                    } else {
                        let d = decls.enum_decl(n)?;
                        let payloads = d.variants.iter().flat_map(|v| v.fields.iter());
                        (d.destr, &d.tparams, payloads.map(|(t, _)| t).collect())
                    };
                if destr == Destr::Linear
                    && let Some(home) = self.env.scope.home_file(n)
                    && home != from
                {
                    return Some(Abandoned::Foreign(n.to_string(), home));
                }
                let sub = subst_for(tparams, args);
                open.push(ty.clone());
                let found = held
                    .into_iter()
                    .find_map(|t| self.abandoned(&t.subst_ty(&sub), from, open));
                open.pop();
                found
            }
            // R-Linear clause 5 refuses a `discard` abandoning a box, a counted cell, a tracked
            // or pool owner or a boxed closure when the value is linear, and R-Forget when it is
            // `destruct`; a continuation, queue or slot table is refused by clause 5 whatever
            // it holds (`Owns::CONTS`).
            Ty::Boxed(..)
            | Ty::Rc(..)
            | Ty::Dyn(..)
            | Ty::Owner(..)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Slots(..) => None,
            // Borrows, pointers, handles and callbacks own nothing they point at; an atomic
            // holds an integer or a boolean; `Fd`, `Mem` and `Group` are no module's (clause 8).
            Ty::Borrow(..)
            | Ty::RRef(..)
            | Ty::Ptr(..)
            | Ty::Slice(..)
            | Ty::Gen(..)
            | Ty::Fn(_)
            | Ty::Atomic(_)
            | Ty::Fd
            | Ty::Mem(_)
            | Ty::Group => None,
            // Hold no type: scalars, strings, byte and lane types.
            Ty::Unit
            | Ty::Int
            | Ty::Bool
            | Ty::Char
            | Ty::Str
            | Ty::Never
            | Ty::Waker
            | Ty::Fixed(_)
            | Ty::Float(_)
            | Ty::Bytes(_)
            | Ty::Simd(..)
            | Ty::Mask(..) => None,
            // Checker-internal: never a surface local's declared type.
            Ty::Error | Ty::NewQueue | Ty::NewSlots | Ty::Answer(_) => None,
        }
    }

    /// Whether `name` is a type parameter of the item being lowered bounded `linear`.
    fn linear_param(&self, name: &str) -> bool {
        TypeParam::types(&self.tparam_decls)
            .any(|tp| tp.name == name && tp.bound.destr == Some(Destr::Linear))
    }

    /// `S-Name` at each struct pattern of `pat`, matched by value at a position of type `ty`
    /// (`None` where not known), that takes apart a struct declared `linear` with a field
    /// private from the pattern's module: its `..` would drop that field, whose obligation is
    /// the module's (R-Linear clause 3). Below a borrow nothing is taken apart.
    pub(super) fn check_pattern_scope(&mut self, pat: &Pat, ty: Option<&ITy>) {
        let ty = ty.map(|t| self.infer.resolve(t));
        if matches!(ty, Some(ITy::Borrow(..))) {
            return;
        }
        let targs = match &ty {
            Some(ITy::Named(_, _, targs)) => targs.as_slice(),
            _ => &[],
        };
        match pat {
            Pat::Struct { st, span, args, .. } => {
                let Some(decl) = self.env.decls.struct_decl(st).cloned() else {
                    return;
                };
                if decl.destr == Destr::Linear
                    && let Some(vis) = self.env.scope.hidden_fields(st, span.file).cloned()
                {
                    let module = self.env.scope.module_display(vis.file);
                    let fields = (vis.private.iter())
                        .map(|f| format!("`{f}`"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    let msg = format!(
                        "pattern `{} {{ … }}` takes apart a linear `{}` outside module `{module}`, \
                         and drops its private field{} {fields}, whose obligation is that \
                         module's (R-Linear clause 3); {}",
                        vis.name,
                        vis.name,
                        if vis.private.len() == 1 { "" } else { "s" },
                        consumers(self.env, st)
                    );
                    self.err(SRule::Name, *span, msg);
                    return;
                }
                let sub = subst_for(&decl.tparams, targs);
                for (f, a) in decl.fields.iter().zip(args) {
                    let fty = subst_ty_to_ity(&f.ty, &sub);
                    self.check_pattern_scope(a, Some(&fty));
                }
            }
            Pat::Ctor {
                en, variant, args, ..
            } => {
                let Some(decl) = self.env.decls.enum_decl(en).cloned() else {
                    return;
                };
                let Some(v) =
                    (self.env.decls.variant_index(en, variant)).map(|i| &decl.variants[i])
                else {
                    return;
                };
                let sub = subst_for(&decl.tparams, targs);
                for ((t, _), a) in v.fields.iter().zip(args) {
                    let fty = subst_ty_to_ity(t, &sub);
                    self.check_pattern_scope(a, Some(&fty));
                }
            }
            Pat::Array { args, .. } => {
                let elem = match &ty {
                    Some(ITy::Array(_, t)) => Some((**t).clone()),
                    _ => None,
                };
                for a in args {
                    self.check_pattern_scope(a, elem.as_ref());
                }
            }
            Pat::Or(alts) => {
                for a in alts {
                    self.check_pattern_scope(a, ty.as_ref());
                }
            }
            Pat::At(_, p) => self.check_pattern_scope(&Rc::clone(p), ty.as_ref()),
            Pat::Any(_)
            | Pat::Slice { .. }
            | Pat::Int { .. }
            | Pat::Char { .. }
            | Pat::Bool(..)
            | Pat::Str { .. } => {}
        }
    }
}

/// How a message names the consumers of struct or enum `core`: its `pub` methods taking
/// `self`, in declaration order, whether this program uses them or not.
pub(super) fn consumers(env: &Env, core: &str) -> String {
    let shown = env.scope.declared_name(core);
    match env.decls.consumers(core) {
        [] => format!(
            "`{shown}` has no `pub` method taking `self`: its module's functions consume it"
        ),
        [one] => format!("consume it with its method `{one}`"),
        many => format!(
            "consume it with one of its methods {}",
            (many.iter().map(|n| format!("`{n}`")))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}
