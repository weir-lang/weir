//! The associated-row tables (design decision 74, surface.md §10): which traits declare a row,
//! the impls that compute a type's row, the functions generic in a row with the stand-in
//! effect each is lowered at, and the row context of the item being lowered. `lower::rows`
//! reads them to copy each generic item at the rows the program reaches.

use std::collections::HashMap;
use std::sync::Arc;

use super::decls::Decls;
use super::layered::Layered;
use crate::syntax::{EffectDecl, Kind, OpDecl, Program, Span, Ty, TypeParam};

/// A row: effect names, sorted, each once. A trait row's effects take their defaults (R-Canon
/// clause 2), so a row names no type argument.
pub type Row = Vec<String>;

pub fn norm(mut r: Row) -> Row {
    r.sort();
    r.dedup();
    r
}

/// How an impl (a closure literal's included) computes a type's row from its own.
#[derive(Clone, Debug)]
pub struct RowImpl {
    pub handler: String,
    pub target: Ty,
    pub tparams: Vec<TypeParam>,
    /// The effects its methods' rows write.
    pub fixed: Row,
    /// Each type parameter whose row the impl's includes, with the trait whose row it is.
    pub params: Vec<(String, String)>,
    /// The row each of `params` has in the handler as lowered.
    pub env0: HashMap<String, Row>,
    /// The handler's own stand-in: a capability of it lets a copy take any wider row.
    pub own: String,
    /// A closure literal's impl, emitted only at the rows the program reaches.
    pub closure: bool,
}

/// One row a function is generic in: its type parameter, the trait bounding it, and the
/// stand-in effect the function is lowered at.
#[derive(Clone, Debug)]
pub struct Slot {
    pub tparam: String,
    pub trait_: String,
    pub stand_in: String,
}

/// An item's row context: each row-bounded type parameter's row and trait, and each atom head a
/// row may write (`F`, `Self`) with the stand-in it names.
#[derive(Clone, Debug, Default)]
pub struct Ctx {
    pub rows: HashMap<String, Row>,
    pub traits: HashMap<String, String>,
    pub atoms: HashMap<String, String>,
}

#[derive(Clone, Default)]
pub struct Rows {
    /// Each trait with an associated row, by Core W name: the row's name (`E`).
    traits: Layered<String, String>,
    /// Per such trait, per op in order: whether its row names `Self::E`.
    trait_ops: Layered<String, Vec<bool>>,
    /// Per trait, its impls (`impls` reads them by trait, in order: `instantiate` seeds its
    /// copies so, which names and orders them, so two elaborations of one program emit them
    /// alike, the memo zipping declarations by position).
    impls: Layered<String, Vec<RowImpl>>,
    /// Each function generic in an associated row, by Core W name.
    fns: Layered<String, Vec<Slot>>,
    /// Each stand-in effect, with how messages and fixes show it (`F::E`).
    stand_ins: Layered<String, String>,
    /// Each stand-in of a function, with the slot's type parameter and trait.
    slot_of: Layered<String, (String, String)>,
    /// Per item generic in a row, its row context (`enter`).
    ctx: Layered<String, Ctx>,
    /// The item being lowered.
    cur: Ctx,
    /// The stand-in effects' declarations not emitted yet, each with the item it stands in for
    /// (whose span it takes).
    decls: Vec<(EffectDecl, String)>,
}

impl Rows {
    /// The tables frozen (`Layered::freeze`): what lowerings over std's share.
    pub fn freeze(self) -> Rows {
        debug_assert!(self.decls.is_empty(), "stand-ins emitted");
        Rows {
            traits: self.traits.freeze(),
            trait_ops: self.trait_ops.freeze(),
            impls: self.impls.freeze(),
            fns: self.fns.freeze(),
            stand_ins: self.stand_ins.freeze(),
            slot_of: self.slot_of.freeze(),
            ctx: self.ctx.freeze(),
            cur: Ctx::default(),
            decls: Vec::new(),
        }
    }
}

impl Rows {
    /// Trait `trait_` declares the associated row `row`.
    pub fn declare_trait_row(&mut self, trait_: String, row: String) {
        self.traits.insert(trait_, row);
    }

    /// Per op of trait `trait_`, in order, whether its row names `Self::E`.
    pub fn set_trait_ops(&mut self, trait_: String, uses_row: Vec<bool>) {
        self.trait_ops.insert(trait_, uses_row);
    }

    /// Whether any trait declares an associated row.
    pub fn any(&self) -> bool {
        !self.traits.is_empty()
    }

    /// Whether trait `trait_` declares an associated row.
    pub fn has_row(&self, trait_: &str) -> bool {
        self.traits.contains_key(trait_)
    }

    /// The name of the associated row trait `trait_` declares (it declares one).
    pub fn row_name(&self, trait_: &str) -> &str {
        &self.traits[trait_]
    }

    /// Whether some trait's associated row is named `name`.
    pub fn names_row(&self, name: &str) -> bool {
        self.traits.values().any(|r| r == name)
    }

    /// Per op of trait `trait_`, whether its row names `Self::E`.
    pub fn uses_row(&self, trait_: &str) -> Option<&[bool]> {
        self.trait_ops.get(trait_).map(Vec::as_slice)
    }

    /// Makes item `name`'s row context the current one (none when it is generic in no row).
    pub fn enter(&mut self, name: &str) {
        self.cur = self.ctx.get(name).cloned().unwrap_or_default();
    }

    pub fn leave(&mut self) {
        self.cur = Ctx::default();
    }

    /// The row context of the item being lowered.
    pub fn current(&self) -> &Ctx {
        &self.cur
    }

    /// The stand-in a row atom headed `head` (`F`, `Self`) names in the item being lowered.
    pub fn atom_stand_in(&self, head: &str) -> Option<&String> {
        self.cur.atoms.get(head)
    }

    /// The row context of item `name`, when it is generic in a row.
    pub fn context(&self, name: &str) -> Option<&Ctx> {
        self.ctx.get(name)
    }

    /// Sets up function `f`'s row context over `params` (each row-bounded type parameter with its
    /// trait; `Self_` written `Self`): one stand-in per parameter, declared in `effects`. `false`
    /// when it has none.
    pub fn enter_fn(&mut self, effects: &mut Decls, f: &str, params: &[(String, String)]) -> bool {
        if params.is_empty() {
            self.ctx.remove(f);
            self.leave();
            return false;
        }
        let mut ctx = Ctx::default();
        let mut slots = Vec::new();
        for (tp, tr) in params {
            let name = format!("{f}__{tp}__E");
            let written = if tp == "Self_" { "Self" } else { tp.as_str() };
            let row = self.traits[tr].clone();
            self.stand_in(effects, &name, f, format!("{written}::{row}"));
            self.slot_of.insert(name.clone(), (tp.clone(), tr.clone()));
            ctx.rows.insert(tp.clone(), vec![name.clone()]);
            ctx.traits.insert(tp.clone(), tr.clone());
            ctx.atoms.insert(written.to_string(), name.clone());
            slots.push(Slot {
                tparam: tp.clone(),
                trait_: tr.clone(),
                stand_in: name,
            });
        }
        self.fns.insert(f.to_string(), slots);
        self.ctx.insert(f.to_string(), ctx);
        self.enter(f);
        true
    }

    /// Sets up the row context of the impl lowering to `handler` over `params`: one stand-in, its
    /// own, declared in `effects`, for its row and every parameter's. Its name.
    pub fn enter_impl(
        &mut self,
        effects: &mut Decls,
        handler: &str,
        params: &[(String, String)],
    ) -> String {
        let own = format!("{handler}__E");
        let shown = format!("Self::{}", "E");
        self.stand_in(effects, &own, handler, shown);
        let mut ctx = Ctx::default();
        ctx.atoms.insert("Self".to_string(), own.clone());
        for (tp, tr) in params {
            ctx.rows.insert(tp.clone(), vec![own.clone()]);
            ctx.traits.insert(tp.clone(), tr.clone());
            ctx.atoms.insert(tp.clone(), own.clone());
        }
        self.ctx.insert(handler.to_string(), ctx);
        self.enter(handler);
        own
    }

    /// Declares the own stand-in of closure impl `handler` in `effects`.
    pub fn closure_stand_in(&mut self, effects: &mut Decls, handler: &str) -> String {
        let own = format!("{handler}__E");
        self.stand_in(effects, &own, handler, "Self::E".to_string());
        own
    }

    /// Declares stand-in effect `name` of item `owner`, shown as `shown`: in `effects` as it is,
    /// filed by no op (it has one, `__row`, which no program names).
    fn stand_in(&mut self, env_effects: &mut Decls, name: &str, owner: &str, shown: String) {
        if self.stand_ins.contains_key(name) {
            return;
        }
        let decl = EffectDecl {
            name: name.to_string(),
            parents: Vec::new(),
            ops: vec![OpDecl {
                kind: Kind::Fallible,
                name: "__row".to_string(),
                params: Vec::new(),
                ret: Ty::Unit,
                ret_span: Span::default(),
                row: None,
                terminates: false,
                ensures: Vec::new(),
                span: Span::default(),
            }],
            span: Span::default(),
            tparams: Vec::new(),
        };
        env_effects.declare_effect_unfiled(name.to_string(), Arc::new(decl.clone()));
        self.decls.push((decl, owner.to_string()));
        self.stand_ins.insert(name.to_string(), shown);
    }

    /// Trait `trait_`'s impl `imp`, after those declared so far.
    pub fn add_impl(&mut self, trait_: String, imp: RowImpl) {
        self.impls.or_default(trait_).push(imp);
    }

    /// The impls of trait `trait_`, in declaration order.
    pub fn impls_of(&self, trait_: &str) -> Option<&[RowImpl]> {
        self.impls.get(trait_).map(Vec::as_slice)
    }

    /// Every impl with its trait, by trait, each trait's in declaration order.
    pub fn impls(&self) -> impl Iterator<Item = (&String, &RowImpl)> {
        let mut traits: Vec<(&String, &Vec<RowImpl>)> = self.impls.iter().collect();
        traits.sort_unstable_by_key(|(t, _)| *t);
        (traits.into_iter()).flat_map(|(t, is)| is.iter().map(move |i| (t, i)))
    }

    /// The impl of `trait_` that serves `ty`, the first whose target matches it, with its type
    /// parameters' arguments: the one `row_of` reads a row from and `Copier::impl_at` copies.
    pub fn serving(&self, trait_: &str, ty: &Ty) -> Option<(&RowImpl, Vec<(String, Ty)>)> {
        self.impls_of(trait_)?.iter().find_map(|imp| {
            let mut sub = Vec::new();
            crate::check::match_pattern(&imp.target, ty, &imp.tparams, &mut sub)
                .then_some((imp, sub))
        })
    }

    /// `ty`'s row as an implementer of `trait_`, its row-bounded type parameters' rows in `cur`;
    /// `None` when no impl of `trait_` serves it. It holds the serving impl's fixed effects.
    pub fn row_of(&self, trait_: &str, ty: &Ty, cur: &HashMap<String, Row>) -> Option<Row> {
        if let Ty::Param(p) = ty {
            return cur.get(p).cloned();
        }
        let (imp, sub) = self.serving(trait_, ty)?;
        let mut row = imp.fixed.clone();
        for (q, tr) in &imp.params {
            let arg = sub.iter().find(|(n, _)| n == q).map(|(_, t)| t)?;
            row.extend(self.row_of(tr, arg, cur)?);
        }
        Some(norm(row))
    }

    /// `ty`'s row as an implementer of `trait_` in the item being lowered (`row_of`).
    pub fn row_here(&self, trait_: &str, ty: &Ty) -> Option<Row> {
        self.row_of(trait_, ty, &self.cur.rows)
    }

    /// Whether effect `effect` is a stand-in.
    pub fn is_stand_in(&self, effect: &str) -> bool {
        self.stand_ins.contains_key(effect)
    }

    /// How messages show stand-in effect `effect` (`F::E`), when it is one.
    pub fn stand_in_shown(&self, effect: &str) -> Option<&String> {
        self.stand_ins.get(effect)
    }

    /// Each stand-in effect with how messages show it, by name.
    pub fn shown_stand_ins(&self) -> impl Iterator<Item = (&str, &str)> {
        (self.stand_ins.iter()).map(|(core, shown)| (core.as_str(), shown.as_str()))
    }

    /// The type parameter and trait of a function's stand-in `stand_in`.
    pub fn slot(&self, stand_in: &str) -> Option<&(String, String)> {
        self.slot_of.get(stand_in)
    }

    /// The rows function `f` is generic in, when it is generic in any.
    pub fn slots(&self, f: &str) -> Option<&[Slot]> {
        self.fns.get(f).map(Vec::as_slice)
    }

    /// Declares the stand-in effects in `prog`, each at its item's span: in that item's file, so
    /// printed and placed with it. An item left out unreached (`Program::unreached`) leaves its
    /// stand-ins out, which only it names.
    pub fn emit_stand_ins(&mut self, prog: &mut Program) {
        let decls = std::mem::take(&mut self.decls);
        if !decls.is_empty() {
            let spans: HashMap<&str, Span> = (prog.fns.iter().map(|f| (f.name.as_str(), f.span)))
                .chain(prog.handlers.iter().map(|h| (h.name.as_str(), h.span)))
                .collect();
            let decls: Vec<EffectDecl> = (decls.into_iter())
                .filter_map(|(mut d, owner)| {
                    d.span = *spans.get(owner.as_str())?;
                    Some(d)
                })
                .collect();
            prog.effects.extend(decls);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A program declares an associated row only once a trait does; per op, the trait says
    /// which name `Self::E`, and a trait with no row says nothing.
    #[test]
    fn trait_rows_are_declared_per_trait() {
        let mut rows = Rows::default();
        assert!(!rows.any());
        rows.declare_trait_row("Tr".into(), "E".into());
        rows.set_trait_ops("Tr".into(), vec![false, true]);
        assert!(rows.any());
        assert_eq!(rows.uses_row("Tr"), Some(&[false, true][..]));
        assert_eq!(rows.uses_row("Other"), None);
    }
}
