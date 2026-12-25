//! Lowering surface types, rows, and type parameters to Core W (surface.md §3, §4).

use std::collections::{HashMap, HashSet};

use super::super::nav::Target;
use super::super::{EditFix, SRule, SurfaceError, read::ast};
use super::closure::fn_core;
use super::env::{Env, TParamBinder, choose_cap_name, hidden_name};
use crate::syntax::{
    AMBIENT, BoundDecl, BoundRowAtom, CapParam, DynHolds, FactTerm, FnTy, HOME, Lane, Len,
    Mutability, OriginPath, ParamSort, ReflectBound, RegionClass, Span, Ty, TypeBoundDecl,
    TypeParam,
};

pub type LoweredRow = (Vec<CapParam>, HashMap<String, Vec<String>>);

/// The names of the type parameters in scope, in order, counted by name once there are more
/// than a few: `contains` is a lookup, not a scan.
#[derive(Clone, Debug, Default)]
pub struct TpNames {
    names: Vec<String>,
    /// How many of `names` are each name, once there are more than `TpNames::SCAN`.
    counts: Option<HashMap<String, usize>>,
}

impl crate::syntax::TpNames for TpNames {
    fn has(&self, n: &str) -> bool {
        self.contains(n)
    }
}

impl TpNames {
    /// Up to this many names are scanned.
    const SCAN: usize = 8;

    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    /// The names of `tparams`' type (not region) parameters.
    pub fn of(tparams: &[TypeParam]) -> TpNames {
        TypeParam::types(tparams)
            .map(|tp| tp.name.clone())
            .collect()
    }

    /// The names of the surface type (not region) parameters `tps`.
    pub fn of_ast(tps: &[ast::TParam]) -> TpNames {
        (tps.iter())
            .filter(|tp| matches!(tp.kind, ast::TParamKind::Type(_)))
            .map(|tp| tp.name.name.clone())
            .collect()
    }

    pub fn contains(&self, name: &str) -> bool {
        match &self.counts {
            Some(counts) => counts.contains_key(name),
            None => self.names.iter().any(|n| n == name),
        }
    }

    pub fn push(&mut self, name: String) {
        if let Some(counts) = &mut self.counts {
            *counts.entry(name.clone()).or_default() += 1;
        }
        self.names.push(name);
        self.count();
    }

    pub fn pop(&mut self) -> Option<String> {
        let name = self.names.pop()?;
        if let Some(counts) = &mut self.counts
            && let Some(n) = counts.get_mut(&name)
        {
            *n -= 1;
            if *n == 0 {
                counts.remove(&name);
            }
        }
        Some(name)
    }

    /// Counts the names once there are more than `SCAN`.
    fn count(&mut self) {
        if self.counts.is_none() && self.names.len() > Self::SCAN {
            let mut counts: HashMap<String, usize> = HashMap::new();
            for n in &self.names {
                *counts.entry(n.clone()).or_default() += 1;
            }
            self.counts = Some(counts);
        }
    }
}

impl FromIterator<String> for TpNames {
    fn from_iter<I: IntoIterator<Item = String>>(iter: I) -> Self {
        let mut names = TpNames {
            names: iter.into_iter().collect(),
            counts: None,
        };
        names.count();
        names
    }
}

impl IntoIterator for TpNames {
    type Item = String;
    type IntoIter = std::vec::IntoIter<String>;

    fn into_iter(self) -> Self::IntoIter {
        self.names.into_iter()
    }
}

impl std::ops::Deref for TpNames {
    type Target = [String];

    fn deref(&self) -> &[String] {
        &self.names
    }
}

/// What a surface type is lowered under (surface.md §4).
#[derive(Clone, Copy)]
pub struct TyScope<'a> {
    /// The type parameters in scope.
    pub tparams: &'a TpNames,
    /// `Self`'s type, in a trait or impl.
    pub self_ty: Option<&'a Ty>,
    /// The home an unwritten homed type takes: `HOME` in struct and enum fields, `r` inside
    /// `Box[r]`/`Ref[r]`/`Gen[r]`, `AMBIENT` elsewhere.
    pub region: &'a str,
    /// The region an unwritten `Box`/`Ref`/`Gen`/`Rc`/`Ptr`/`Mem` or boxed closure takes: `HOME`
    /// in struct and enum fields (which name no other but `heap`), `AMBIENT` elsewhere. Not
    /// changed by `in_region`, so `Box<Box<T>> in s` in a signature keeps its inner box in `_`.
    pub unwritten: &'a str,
    /// The Core W name of the value an origin path starts from (`Env::local_name`).
    pub value: &'a dyn Fn(&str) -> String,
    /// The Core W name of a region written by name.
    pub region_core: &'a dyn Fn(&str) -> String,
}

impl<'a> TyScope<'a> {
    /// Type parameters `tparams`, no `Self`, the ambient region, values named as written.
    pub fn new(tparams: &'a TpNames) -> Self {
        TyScope {
            tparams,
            self_ty: None,
            region: AMBIENT,
            unwritten: AMBIENT,
            value: &str::to_string,
            region_core: &str::to_string,
        }
    }

    /// A struct field or enum payload: every unwritten region is the holder's `home`.
    pub fn in_field(self) -> Self {
        TyScope {
            region: HOME,
            unwritten: HOME,
            ..self
        }
    }

    pub fn with_self(self, self_ty: Option<&'a Ty>) -> Self {
        TyScope { self_ty, ..self }
    }

    pub fn with_values(self, value: &'a dyn Fn(&str) -> String) -> Self {
        TyScope { value, ..self }
    }

    pub fn with_regions(self, region_core: &'a dyn Fn(&str) -> String) -> Self {
        TyScope {
            region_core,
            ..self
        }
    }

    pub fn in_region<'b>(self, region: &'b str) -> TyScope<'b>
    where
        'a: 'b,
    {
        TyScope { region, ..self }
    }

    /// Every unwritten region in `binder`: a boxed closure type's elided one (`lower_fn_ty`).
    pub fn elided_in<'b>(self, binder: &'b str) -> TyScope<'b>
    where
        'a: 'b,
    {
        TyScope {
            region: binder,
            unwritten: binder,
            ..self
        }
    }

    /// The region a constructor with region slot `reg` takes: as written, else `unwritten`.
    fn slot(&self, reg: &Option<ast::Region>) -> String {
        reg.as_ref().map_or_else(
            || self.unwritten.to_string(),
            |r| (self.region_core)(&r.name),
        )
    }
}

/// What a row belongs to (surface.md §3): what a limit named in it is told, and where its bare
/// atoms take their effect's `default`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RowSite {
    /// A function or method: its limit is written `within L` before the row, where the fix for
    /// a limit named in the row moves it; the effect's `default` filled.
    Fn(LimitSlot),
    /// A `fn` type: as a function's.
    FnType(LimitSlot),
    /// A boxed closure's `dyn Fn` type: no limit, the `default` filled.
    Dyn,
    /// A closure literal: no limit, the `default` filled.
    Closure,
    /// A handler's, as written: no limit; its clauses run within their installer's.
    Handler,
    /// The methods' rows of `impl Tr for T`, the handler it lowers to: as a handler's.
    TraitImpl,
    /// Drop glue's, as written: no limit; it runs within its destroyer's.
    Drop,
    /// A trait method declaration's, as written: no limit.
    TraitMethod,
}

impl RowSite {
    /// Whether a bare atom takes its effect's `default`: everywhere but where the row is
    /// inferred where the handler is installed or the value destroyed.
    fn fills_default(self) -> bool {
        !matches!(
            self,
            RowSite::Handler | RowSite::TraitImpl | RowSite::Drop | RowSite::TraitMethod
        )
    }

    /// What the site says of limit `l` written in its row or after `within` (the owner's
    /// sentences, round r12553): a function and a `fn` type write it `within l`.
    pub fn limit_sentence(self, l: &str) -> String {
        match self {
            RowSite::Fn(_) | RowSite::FnType(_) => {
                format!("`{l}` is a limit: write `within {l}` before `with`")
            }
            RowSite::Dyn => format!(
                "a boxed closure's type takes no limit: its row is all a call of it may do (R-Dyn); limit the code that calls it, `within {l} {{ … }}`"
            ),
            RowSite::Closure => format!(
                "a closure literal takes no limit: write its body `within {l} {{ … }}`, or limit the `fn` type it is passed as, `fn(…) within {l}`"
            ),
            RowSite::Handler | RowSite::TraitImpl => format!(
                "a handler takes no limit: its clauses run within the limit of the code that installs it or is handed it (R-Residual, R-BoundSupply); write `within {l}` on that function, or `within {l} {{ … }}` around the `with`"
            ),
            RowSite::Drop => "drop glue takes no limit: it runs within the limit of the code that destroys the value (R-Residual); limit that function".to_string(),
            RowSite::TraitMethod => {
                "a trait method takes no limit: limit the functions that call it".to_string()
            }
        }
    }
}

/// Where a function's or a `fn` type's limit is written, for the fix that moves a limit's name
/// out of its row.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct LimitSlot {
    /// The `within B` already written: the fix adds ` + L` after `B`.
    pub within: Option<Span>,
    /// A `fn` type's `portable`, written before its row: the fix writes `within L` before it.
    pub portable: Option<Span>,
    /// A function's return type ending in a `fn` type, which would take the `within`, or a `fn`
    /// type whose slot a closure literal's return type closes: the fix parenthesises it.
    pub paren_ret: Option<Span>,
}

/// `S-Name` at `within B` written at `site`, which takes no limit (owner answer 7); `B` is
/// lowered for its names' sake.
pub fn refuse_within(env: &mut Env, w: &ast::Within, site: RowSite) {
    let b = lower_bound_expr(env, &w.expr);
    env.err(SRule::Name, w.at, site.limit_sentence(&b.to_string()));
}

/// `S-Name` at each atom of `row` in `limits`, a limit's name, with `site`'s sentence; at a
/// function or a `fn` type, with the fix that writes them all `within …` before the row.
fn limits_in_row(env: &mut Env, row: &[ast::RowAtom], limits: &[&ast::RowAtom], site: RowSite) {
    let fix = match site {
        RowSite::Fn(slot) | RowSite::FnType(slot) => Some(within_fix(row, limits, slot)),
        _ => None,
    };
    for ra in limits {
        let mut e = SurfaceError::new(
            SRule::Name,
            ra.span,
            site.limit_sentence(&ra.atom.to_string()),
        );
        e.fix = fix.clone().map(Box::new);
        env.report.push(e);
    }
}

/// The fix taking `limits` out of `row` and writing them `within L1 + L2` before it (after the
/// `within` already written, else in place of `with` when the row empties), the return type
/// `slot` names parenthesised. Each deletion stays on its line: an atom goes with its comma and
/// the spaces on its line around them, the last kept atom's comma with a removed last atom.
fn within_fix(row: &[ast::RowAtom], limits: &[&ast::RowAtom], slot: LimitSlot) -> EditFix {
    let gone = |a: &ast::RowAtom| limits.iter().any(|l| std::ptr::eq(*l, a));
    let joined = (limits.iter().map(|l| l.atom.to_string()))
        .collect::<Vec<_>>()
        .join(" + ");
    let with = row[0].with;
    let point = |at: u32| Span {
        lo: at,
        hi: at,
        ..with
    };
    let all = limits.len() == row.len();
    let mut cuts: Vec<Span> = Vec::new();
    // The last kept atom's comma and the spaces after it, which a removed last atom takes.
    let mut kept = [None, None];
    for (i, a) in row.iter().enumerate() {
        let next_gap = row.get(i + 1).and_then(|n| n.gap);
        if !gone(a) {
            kept = [a.comma, next_gap];
            continue;
        }
        cuts.push(a.span);
        match a.comma {
            Some(c) => cuts.extend([Some(c), next_gap].into_iter().flatten()),
            None => cuts.extend(kept.into_iter().chain([a.gap]).flatten()),
        }
        if all {
            cuts.extend(a.gap);
        }
    }
    cuts.sort_by_key(|s| s.lo);
    let mut edits: Vec<(Span, String)> = Vec::new();
    for c in cuts {
        match edits.last_mut() {
            Some((last, _)) if c.lo <= last.hi => last.hi = last.hi.max(c.hi),
            _ => edits.push((c, String::new())),
        }
    }
    match (slot.within, slot.portable, all) {
        (Some(w), _, all) => {
            edits.push((point(w.hi), format!(" + {joined}")));
            if all {
                edits.push((with, String::new()));
            }
        }
        (None, Some(p), all) => {
            edits.push((point(p.lo), format!("within {joined} ")));
            if all {
                edits.push((with, String::new()));
            }
        }
        (None, None, true) => edits.push((with, format!("within {joined}"))),
        (None, None, false) => edits.push((point(with.lo), format!("within {joined} "))),
    }
    if let (Some(r), None) = (slot.paren_ret, slot.within) {
        edits.push((point(r.lo), "(".to_string()));
        edits.push((point(r.hi), ")".to_string()));
    }
    EditFix {
        title: "write `within`".to_string(),
        applicable: true,
        edits,
    }
}

/// The item of type `t`, lowered under no type parameter, whose Core W name is one of `tparams`.
fn hidden<'t>(t: &'t Ty, tparams: &TpNames) -> Option<&'t str> {
    match t {
        Ty::Named(n, _, _) if tparams.contains(n) => Some(n),
        _ => t.children().find_map(|t| hidden(t, tparams)),
    }
}

/// Lowers a surface `with` row into `(Vec<CapParam>, atom_to_cap_map)`; a limit's name in it is
/// `S-Name` with `site`'s sentence (`limits_in_row`). `taken` contains names already used by the
/// item's other binders (`tparams`, `params`, etc.).
pub fn lower_row(
    env: &mut Env,
    row: &[ast::RowAtom],
    sc: TyScope<'_>,
    taken: &mut HashSet<String>,
    site: RowSite,
) -> LoweredRow {
    let mut caps = Vec::new();
    let mut limits = Vec::new();
    let mut atom_to_caps: HashMap<String, Vec<String>> = HashMap::new();
    // Per effect of an atom with no written name, the first such atom's place in `caps`.
    let mut bare_atoms: HashMap<String, (usize, &ast::RowAtom)> = HashMap::new();
    let row = super::named_rows::expand(env, row, sc.tparams);
    let no_tparams = TpNames::default();

    for ra in row.iter() {
        let from_file = ra.atom.name.span.file;
        let is_bare = ra.name.is_none()
            && ra.targs.is_empty()
            && ra.region.is_none()
            && ra.bound.is_empty()
            && !ra.reserve;

        // `T::E` (`Self::E`): the associated row of a type parameter, its item's stand-in
        // (design decision 74), one capability however many atoms name it.
        if let [head] = &ra.atom.module[..]
            && env.rows.names_row(&ra.atom.name.name)
            && head.name.starts_with(char::is_uppercase)
        {
            let Some(s) = env.rows.atom_stand_in(&head.name).cloned() else {
                let msg = format!(
                    "`{}` has no associated row here: `{}` must be a type parameter of this item bounded by a trait declaring `row {};`",
                    ra.atom, head.name, ra.atom.name.name
                );
                env.err(SRule::Type, ra.span, msg);
                continue;
            };
            if let Some(c) = caps.iter().find(|c: &&CapParam| c.effect == s) {
                let name = c.name.clone();
                atom_to_caps
                    .entry(ra.atom.to_string())
                    .or_default()
                    .push(name);
                continue;
            }
            // Named apart from every surface name: `Self`'s would otherwise be `self`, which a
            // method's `self.m()` then performs on.
            let cap_name = match &ra.name {
                Some(n) => n.name.clone(),
                None => choose_cap_name(&format!("__row_{}", head.name), taken),
            };
            // The attributes written on it (`F::E portable`) bound the stand-in, and each
            // capability a copy at a row puts in its place (`rows::expand_caps`).
            if !ra.bound.kinds.is_empty() || ra.bound.row.is_some() || !ra.bound.inside.is_empty() {
                let msg = format!(
                    "`{}` is a row, not one capability: its bound takes attributes only (`{} portable`)",
                    ra.atom, ra.atom
                );
                env.err(SRule::Name, ra.span, msg);
            }
            let bound = BoundDecl {
                attrs: ra.bound.attrs.clone(),
                opt_in: ra.bound.opt_in.clone(),
                span: ra.bound.span,
                ..BoundDecl::default()
            };
            taken.insert(cap_name.clone());
            atom_to_caps
                .entry(ra.atom.to_string())
                .or_default()
                .push(cap_name.clone());
            caps.push(CapParam {
                name: cap_name,
                effect: s,
                region: None,
                bound,
                span: ra.span,
                binder: ra.name.as_ref().map(|n| n.span),
                effect_args: Vec::new(),
                reserve: false,
            });
            continue;
        }

        if is_bare && ra.by.is_none() && env.resolve_bound_in(from_file, &ra.atom).is_some() {
            limits.push(ra);
            continue;
        }

        let effect = match &ra.by {
            Some(by) => Some(by.effect.clone()),
            None => env.resolve_effect_atom_in(from_file, &ra.atom),
        };
        let Some(effect) = effect else {
            let declared = pascal(&ra.atom.name.name);
            let hint = if ra.atom.module.is_empty()
                && declared != ra.atom.name.name
                && env.peek_effect_in(from_file, &declared)
            {
                format!(" (a row names an effect as declared: `{declared}`)")
            } else {
                String::new()
            };
            env.unknown_qual(from_file, &ra.atom, "effect or limit", &hint);
            continue;
        };

        let effect_args: Vec<(Ty, Span)> = (ra.targs.iter())
            .map(|t| match &ra.by {
                // Read where the row is declared, and reported where it is named.
                Some(_) => (lower_ty(env, t, TyScope::new(&no_tparams)), ra.span),
                None => (lower_ty(env, t, sc.in_region(AMBIENT)), t.span),
            })
            .collect();

        // Core W tells a type parameter from an item by name alone.
        if let Some(by) = &ra.by
            && let Some(n) = effect_args.iter().find_map(|(t, _)| hidden(t, sc.tparams))
        {
            let msg = format!(
                "type parameter `{n}` hides the type `{n}` that row `{}` names: rename the parameter",
                by.row
            );
            env.err(SRule::Name, ra.span, msg);
        }

        if let Some(r) = &ra.region {
            record_region_use(env, r);
        }
        let region = ra.region.as_ref().map(|r| (sc.region_core)(&r.name));
        let mut bound = ra.bound.clone();
        if site.fills_default()
            && !ast::writes_policy(&bound)
            && let Some(d) = env.decls.effect_default(&effect)
        {
            bound.attrs.extend_from_slice(&d.attrs);
            bound.opt_in.clone_from(&d.opt_in);
        }
        if let Some(row_atoms) = &mut bound.row {
            let resolve = |env: &mut Env, n: &mut String, row: bool| {
                let dummy = ast::QualName::bare(ast::Ident {
                    name: n.clone(),
                    span: ra.span,
                });
                let resolved = match row {
                    true => env.resolve_row_atom_in(from_file, &dummy),
                    // A wildcard's `names except` list, as a bound's (`lower_bound_expr`).
                    false => {
                        let r = env.resolve_effect_atom_in(from_file, &dummy);
                        if r.is_none() {
                            env.unknown_qual(from_file, &dummy, "effect", "");
                        }
                        r
                    }
                };
                if let Some(r) = resolved {
                    *n = r;
                }
            };
            for a in row_atoms.iter_mut() {
                match a {
                    BoundRowAtom::Name(n) => resolve(env, n, true),
                    BoundRowAtom::Rest { except, .. } => {
                        for n in except.iter_mut().flatten() {
                            resolve(env, n, false);
                        }
                    }
                }
            }
        }

        if ra.name.is_none() {
            let first = bare_atoms.get(&effect).copied();
            if let Some((i, first)) = first
                && (first.by.is_some() || ra.by.is_some())
            {
                // Two rows, or a row and the signature, that say the same are one capability.
                let had: &CapParam = &caps[i];
                let bare = |b: &BoundDecl| BoundDecl {
                    span: None,
                    ..b.clone()
                };
                let args =
                    |of: &[(Ty, Span)]| of.iter().map(|(t, _)| t.clone()).collect::<Vec<_>>();
                let same = args(&had.effect_args) == args(&effect_args)
                    && had.region == region
                    && bare(&had.bound) == bare(&bound);
                if !same {
                    let by = |a: &ast::RowAtom| match &a.by {
                        Some(by) => format!("in row `{}`", by.row),
                        None => "in the signature".to_string(),
                    };
                    let msg = format!(
                        "`{0}` is written {1} and otherwise {2}: write that row's atoms in its place, with one `{0}` or each named (`c: {0}`)",
                        ra.atom,
                        by(first),
                        by(ra)
                    );
                    env.err(SRule::Name, ra.span, msg);
                }
                let name = had.name.clone();
                (atom_to_caps.entry(ra.atom.to_string()).or_default()).push(name);
                continue;
            }
            if first.is_some() {
                env.err(
                    SRule::Name,
                    ra.span,
                    format!(
                        "two capabilities of `{}` in one row need written names (`c: {}`)",
                        ra.atom, ra.atom
                    ),
                );
            } else {
                bare_atoms.insert(effect.clone(), (caps.len(), ra));
            }
        }

        let cap_name = match &ra.name {
            Some(n) => {
                if taken.contains(&n.name) {
                    env.err(
                        SRule::Name,
                        n.span,
                        format!("duplicate binder `{}`", n.name),
                    );
                }
                taken.insert(n.name.clone());
                n.name.clone()
            }
            None => choose_cap_name(&ra.atom.name.name, taken),
        };

        atom_to_caps
            .entry(ra.atom.to_string())
            .or_default()
            .push(cap_name.clone());

        if let Some(n) = &ra.name {
            env.nav.record_decl(Target::Local(n.span), n.span);
        }
        if ra.reserve && !matches!(site, RowSite::Fn(_)) {
            let msg = "`reserve` is written only in a function's row: a `pub fn` keeps a capability it does not use yet (R-UnusedCap)";
            env.err(SRule::Name, ra.span, msg);
        }
        caps.push(CapParam {
            name: cap_name,
            effect,
            region,
            bound,
            span: ra.span,
            binder: ra.name.as_ref().map(|n| n.span),
            effect_args,
            reserve: ra.reserve && matches!(site, RowSite::Fn(_)),
        });
    }

    if !limits.is_empty() {
        limits_in_row(env, &row, &limits, site);
    }
    (caps, atom_to_caps)
}

/// A written bound expression (`limit N = B;`, `within B`) in Core W: each `limit` name
/// and each effect of a `names` list resolved; an `S-Name` for each naming nothing.
pub fn lower_bound_expr(env: &mut Env, e: &ast::BoundExpr) -> crate::syntax::BoundExpr {
    let from_file = e.span.file;
    let effects = |env: &mut Env, qs: &[ast::QualName]| -> Vec<String> {
        (qs.iter())
            .filter_map(|q| {
                let r = env.resolve_effect_atom_in(from_file, q);
                if r.is_none() {
                    env.unknown_qual(from_file, q, "effect", "");
                }
                r
            })
            .collect()
    };
    let terms = (e.terms.iter())
        .filter_map(|t| match t {
            ast::BoundTerm::Named(q) => {
                let r = env.resolve_bound_in(from_file, q);
                if r.is_none() {
                    env.unknown_qual(from_file, q, "limit", "");
                }
                r.map(crate::syntax::BoundTerm::Named)
            }
            ast::BoundTerm::Parts {
                names,
                ground,
                edges,
            } => Some(crate::syntax::BoundTerm::Parts {
                names: names.as_ref().map(|n| match n {
                    ast::BoundNames::Any => crate::syntax::BoundNames::Any,
                    ast::BoundNames::Only(qs) => crate::syntax::BoundNames::Only(effects(env, qs)),
                    ast::BoundNames::Except(qs) => {
                        crate::syntax::BoundNames::Except(effects(env, qs))
                    }
                }),
                ground: *ground,
                edges: *edges,
            }),
        })
        .collect();
    crate::syntax::BoundExpr { terms }
}

/// `parse_error` as `ParseError`: the declared spelling a misspelt row atom most likely meant.
fn pascal(s: &str) -> String {
    s.split('_')
        .flat_map(|w| {
            let mut c = w.chars();
            c.next()
                .map(|f| f.to_ascii_uppercase())
                .into_iter()
                .chain(c)
        })
        .collect()
}

/// Lowers type parameters per surface.md §3:
/// `drops {atom, …}` on `fn`/`handler` (`atom_to_caps: Some(...)`) resolves to capability parameter names;
/// on `struct`/`enum` (`atom_to_caps: None`) resolves to effect names. The parser admits each
/// bound at most once, and a default only on an effect's parameters.
pub fn lower_tparams(
    env: &mut Env,
    tps: &[ast::TParam],
    scope: Span,
    atom_to_caps: Option<&HashMap<String, Vec<String>>>,
) -> Vec<TypeParam> {
    lower_tparams_full(env, tps, scope, atom_to_caps, None, None)
}

pub fn lower_tparams_full(
    env: &mut Env,
    tps: &[ast::TParam],
    scope: Span,
    atom_to_caps: Option<&HashMap<String, Vec<String>>>,
    mut trait_caps: Option<(&mut Vec<CapParam>, &mut HashSet<String>)>,
    self_ty: Option<&Ty>,
) -> Vec<TypeParam> {
    let mut out = Vec::new();
    let mut seen_names = TpNames::default();
    let all_tp_names = TpNames::of_ast(tps);
    // An item whose bounds carry capabilities takes a hidden parameter per open associated type.
    let hidden = match trait_caps {
        Some(_) => env.register_bounds(tps, scope),
        None => Vec::new(),
    };

    for tp in tps {
        env.scope.add_tparam_binder(TParamBinder {
            scope,
            name: tp.name.name.clone(),
            at: tp.name.span,
        });
        env.nav
            .record_decl(Target::TypeParam(tp.name.span), tp.name.span);
        let bound = match &tp.kind {
            ast::TParamKind::Region => TypeBoundDecl {
                sort: ParamSort::Region,
                span: Some(tp.span),
                ..TypeBoundDecl::default()
            },
            ast::TParamKind::Type(bounds) => {
                let site = BoundSite {
                    scope,
                    tp_names: &all_tp_names,
                    atom_to_caps,
                    self_ty,
                };
                lower_bounds(env, &tp.name, bounds, tp.span, site, &mut trait_caps)
            }
        };
        let default = (tp.default.as_ref()).map(|d| {
            let sc = TyScope::new(&seen_names).with_self(self_ty);
            (lower_ty(env, d, sc), d.span)
        });
        if bound.sort == ParamSort::Type {
            seen_names.push(tp.name.name.clone());
        }
        out.push(TypeParam {
            name: tp.name.name.clone(),
            bound,
            default,
            span: tp.span,
        });
    }
    out.extend(hidden);
    out
}

/// Where a list of bounds is lowered: the item's type parameter scope and names, its row's
/// atoms (`drops`; `None` on a type declaration), and `Self`'s type.
#[derive(Clone, Copy)]
pub struct BoundSite<'a> {
    pub scope: Span,
    pub tp_names: &'a TpNames,
    pub atom_to_caps: Option<&'a HashMap<String, Vec<String>>>,
    pub self_ty: Option<&'a Ty>,
}

/// The bounds `bounds` of type parameter `owner` (written at `at`): its kind bounds, and, with
/// `trait_caps`, a capability per trait bound (surface.md §3, §10).
pub fn lower_bounds(
    env: &mut Env,
    owner: &ast::Ident,
    bounds: &[ast::TBound],
    at: Span,
    site: BoundSite<'_>,
    trait_caps: &mut Option<(&mut Vec<CapParam>, &mut HashSet<String>)>,
) -> TypeBoundDecl {
    let BoundSite {
        scope,
        tp_names: all_tp_names,
        atom_to_caps,
        self_ty,
    } = site;
    let mut bound = TypeBoundDecl::default();
    for b in bounds {
        match b {
            ast::TBound::Destr(d, _) => bound.destr = Some(*d),
            ast::TBound::Copy(_) => bound.copy = true,
            ast::TBound::Portable(_) => bound.portable = true,
            ast::TBound::Fix(_) => bound.fix = true,
            ast::TBound::Owned(_) => bound.owned = true,
            ast::TBound::Drops(atoms, _) => {
                let mut ds = Vec::new();
                for a in atoms {
                    let at = a.span();
                    let from_file = a.name.span.file;
                    let written = atom_to_caps.and_then(|m| m.get(&a.to_string()));
                    match (written, a.module.is_empty() && atom_to_caps.is_some()) {
                        (Some(cnames), _) => {
                            if cnames.len() > 1 {
                                let msg =
                                    format!("ambiguous capability atom `{a}` in `drops` bound");
                                env.err(SRule::Name, at, msg);
                            }
                            if let Some(first) = cnames.first() {
                                ds.push((first.clone(), at));
                            }
                        }
                        (None, true) => ds.push((a.name.name.clone(), at)),
                        (None, false) => match env.resolve_effect_atom_in(from_file, a) {
                            Some(eff) => ds.push((eff, at)),
                            None => env.unknown_qual(from_file, a, "effect", " in `drops`"),
                        },
                    }
                }
                bound.drops = Some(ds);
            }
            ast::TBound::Trait(tr, args, fixed) => {
                let from_file = tr.name.span.file;
                let bare = tr.module.is_empty();
                // `Fn0`–`Fn3` (and `Fn(…) -> R`) name `std::fun`'s closure traits
                // wherever it is loaded (surface.md §10, decision 4078).
                let tr_core = (env.lookup_qual(from_file, tr))
                    .or_else(|| {
                        let core = fn_core(&tr.name.name).filter(|_| bare)?;
                        env.decls.is_trait(core).then(|| core.to_string())
                    })
                    .unwrap_or_else(|| tr.name.name.clone());
                if !env.decls.is_trait(&tr_core) {
                    let hint = match fn_core(&tr.name.name).filter(|_| bare) {
                        Some(_) => {
                            "; the closure traits are `std::fun`'s: load it (`use std::fun::{};`)"
                        }
                        None => "",
                    };
                    env.unknown_qual(from_file, tr, "trait", hint);
                    continue;
                }
                if let Some((caps, taken)) = trait_caps {
                    let cap_name = choose_cap_name(&tr.name.name, taken);
                    let mut effect_args = vec![(Ty::Param(owner.name.clone()), owner.span)];
                    for a in args {
                        let sc = TyScope::new(all_tp_names).with_self(self_ty);
                        effect_args.push((lower_ty(env, a, sc), a.span));
                    }
                    let sc = TyScope::new(all_tp_names).with_self(self_ty);
                    effect_args.extend(bound_args(env, &tr_core, owner, fixed, scope, sc));
                    // Only a canonical installation supplies it, whose clause row is
                    // the trait bound's (R-Canon clause 7), so the parameter says so
                    // and a Δ_inst op of an unknown handler lends only through it.
                    let row = ((env.decls.trait_sig(&tr_core).expect("declared"))
                        .clause_row
                        .as_ref())
                    .map(|r| r.iter().cloned().map(BoundRowAtom::Name).collect());
                    let span = row.is_some().then_some(tr.span());
                    caps.push(CapParam {
                        name: cap_name,
                        effect: tr_core,
                        region: None,
                        bound: BoundDecl {
                            row,
                            span,
                            ..BoundDecl::default()
                        },
                        span: tr.span(),
                        binder: None,
                        effect_args,
                        reserve: false,
                    });
                }
            }
            ast::TBound::Reflect {
                structs_only,
                traits,
                ..
            } => {
                let mut out = Vec::new();
                for tr in traits {
                    let from_file = tr.name.span.file;
                    match env.lookup_qual(from_file, tr) {
                        Some(core) if env.decls.is_trait(&core) => out.push((core, tr.span())),
                        _ => env.unknown_qual(from_file, tr, "trait", " in `reflect`"),
                    }
                }
                bound.reflect = Some(ReflectBound {
                    structs_only: *structs_only,
                    traits: out,
                });
            }
        }
    }
    let has_non_trait_bound = bounds.iter().any(|b| !matches!(b, ast::TBound::Trait(..)));
    if has_non_trait_bound {
        bound.span = Some(at);
    }
    bound
}

/// The arguments bound `tp: Tr<τ̄, X = U>` gives `Tr`'s associated types (`tr_core`'s), in
/// order: `U` where written (bound to `tp::X` over `scope`), else the hidden `tp__X`. `S-Name`
/// for a binding `Tr` declares no associated type for.
fn bound_args(
    env: &mut Env,
    tr_core: &str,
    tp: &ast::Ident,
    fixed: &[(ast::Ident, ast::Ty)],
    scope: Span,
    sc: TyScope<'_>,
) -> Vec<(Ty, Span)> {
    let tsig = (env.decls.trait_sig(tr_core).expect("declared")).clone();
    for (n, _) in fixed.iter().filter(|(n, _)| !tsig.assoc.contains(&n.name)) {
        let msg = format!(
            "`{}` declares no associated type `{}`",
            tsig.surface_name, n.name
        );
        env.err(SRule::Name, n.span, msg);
    }
    let mut out = Vec::new();
    for x in &tsig.assoc {
        match fixed.iter().find(|(n, _)| n.name == *x) {
            Some((_, t)) => {
                let ty = lower_ty(env, t, sc);
                env.scope.bind_assoc(scope, &tp.name, x, ty.clone());
                out.push((ty, t.span));
            }
            None => out.push((Ty::Param(hidden_name(&tp.name, x)), tp.span)),
        }
    }
    out
}

/// A region name in a type or row (`Box[r]`, `Named[r]`, `with Net[r]`): a region binder is a use.
fn record_region_use(env: &mut Env, r: &ast::Region) {
    if let Some(at) = env.scope.tparam_binder(&r.name, r.span) {
        env.nav.record_use(r.span, Target::TypeParam(at));
    }
}

/// The Core W names of `std::tuple`'s structs, by arity from 2 (decision 4486).
pub const TUPLES: [&str; 5] = [
    "Tuple2__std__tuple",
    "Tuple3__std__tuple",
    "Tuple4__std__tuple",
    "Tuple5__std__tuple",
    "Tuple6__std__tuple",
];

/// The Core W struct of the tuple of `n` components, or `S-Type` at `span`: a tuple has 2 to 6.
pub fn tuple_core(env: &mut Env, n: usize, span: Span) -> Option<&'static str> {
    let core = n.checked_sub(2).and_then(|i| TUPLES.get(i)).copied();
    if core.is_none() {
        let msg = format!("a tuple has 2 to 6 components, not {n}: name a struct instead");
        env.err(SRule::Type, span, msg);
    }
    core
}

/// Lowers a surface `ast::Ty` to Core W `Ty` (surface.md §4).
pub fn lower_ty(env: &mut Env, ty: &ast::Ty, sc: TyScope<'_>) -> Ty {
    let named_region = match &ty.kind {
        ast::TyKind::Named { region, .. }
        | ast::TyKind::Box(_, region)
        | ast::TyKind::Ref(_, region)
        | ast::TyKind::Gen(_, region)
        | ast::TyKind::Ptr(_, region)
        | ast::TyKind::Mem(region)
        | ast::TyKind::Rc(_, _, region) => region.as_ref(),
        _ => None,
    };
    if let Some(r) = named_region {
        record_region_use(env, r);
    }
    match &ty.kind {
        ast::TyKind::Unit => Ty::Unit,
        ast::TyKind::Tuple(elems) => {
            let Some(core) = tuple_core(env, elems.len(), ty.span) else {
                return Ty::Error;
            };
            let args = elems.iter().map(|t| lower_ty(env, t, sc)).collect();
            Ty::Named(core.into(), None, args)
        }
        ast::TyKind::Int => Ty::Int,
        ast::TyKind::Bool => Ty::Bool,
        ast::TyKind::Char => Ty::Char,
        ast::TyKind::Str => Ty::Str,
        ast::TyKind::Never => Ty::Never,
        ast::TyKind::Fixed(it) => Ty::Fixed(*it),
        ast::TyKind::Float(ft) => Ty::Float(*ft),
        // `[T; N]`: `Array[N] T` (R-Array); the length bound and a `const`'s value are Core W's
        // (W-Type, W-Const clause 3). An unsized `[T]` is a type only behind a borrow.
        ast::TyKind::Array(elem, len) => {
            let elem = lower_ty(env, elem, sc);
            let n = match len {
                Some(ast::ByteLen::Lit(n)) => Len::Lit(*n),
                Some(ast::ByteLen::Const(path)) => match env.resolve_const(path) {
                    Some(core) => Len::Const(core.into(), None),
                    None => return Ty::Error,
                },
                None => {
                    let msg = format!(
                        "`[{elem}]` is unsized: write `[{elem}; N]`, `&[{elem}]` or `&mut [{elem}]`"
                    );
                    env.err(SRule::Type, ty.span, msg);
                    return Ty::Error;
                }
            };
            Ty::Array(n, Box::new(elem))
        }
        // `N` lanes of a fixed-width integer or float type; the count's power of two and the
        // 64-byte bound are Core W's (W-Type), as is a `const` count's value (W-Const clause 3).
        ast::TyKind::Simd { mask, lane, lanes } => {
            let lane_ty = lower_ty(env, lane, sc);
            let Some(l) = Lane::of(&lane_ty) else {
                if lane_ty != Ty::Error {
                    let msg = format!(
                        "a vector's lanes are a fixed-width integer or float type, not `{lane_ty}`"
                    );
                    env.err(SRule::Type, lane.span, msg);
                }
                return Ty::Error;
            };
            let n = match lanes {
                ast::ByteLen::Lit(n) => Len::Lit(*n),
                ast::ByteLen::Const(path) => match env.resolve_const(path) {
                    Some(core) => Len::Const(core.into(), None),
                    None => return Ty::Error,
                },
            };
            if *mask {
                Ty::Mask(n, l)
            } else {
                Ty::Simd(n, l)
            }
        }
        ast::TyKind::Waker => Ty::Waker,
        ast::TyKind::Fd => Ty::Fd,
        ast::TyKind::Arena => Ty::Owner(RegionClass::Arena, None, Vec::new()),
        ast::TyKind::SelfTy => match sc.self_ty {
            Some(st) => st.clone(),
            None => {
                env.err(
                    SRule::Name,
                    ty.span,
                    "`Self` is only valid in traits and impls",
                );
                Ty::Error
            }
        },
        ast::TyKind::Named { path, args, region }
            if path.len() == 1
                && path[0].name == "Bytes"
                && args.is_empty()
                && region.is_none()
                && env.scope.item_named(ty.span.file, "Bytes").is_none() =>
        {
            env.err(
                SRule::Name,
                ty.span,
                "there is no `Bytes` type: write `[u8]` (unsized, behind `&` or `&mut`) or `[u8; N]`",
            );
            Ty::Error
        }
        ast::TyKind::Named { path, args, .. }
            if path.len() == 1
                && path[0].name == "Slice"
                && !args.is_empty()
                && env.scope.item_named(ty.span.file, "Slice").is_none() =>
        {
            env.err(
                SRule::Name,
                ty.span,
                "write `[T]` instead of `Slice<T>` behind `&` or `&mut`; a slice names no region",
            );
            Ty::Error
        }
        ast::TyKind::Named { path, args, region } => {
            let reg = region.as_ref().map(|r| (sc.region_core)(&r.name));
            // `I::X`, `Self::X`: an associated type (surface.md §10).
            if let [owner, name] = &path[..]
                && args.is_empty()
                && reg.is_none()
                && (owner.name == "Self" || sc.tparams.contains(&owner.name))
            {
                return env.project(owner, name);
            }
            if path.len() == 1
                && args.is_empty()
                && reg.is_none()
                && sc.tparams.contains(&path[0].name)
            {
                if let Some(at) = env.scope.tparam_binder(&path[0].name, path[0].span) {
                    env.nav.record_use(path[0].span, Target::TypeParam(at));
                }
                return Ty::Param(path[0].name.clone());
            }
            // `Group` is the built-in type unless an item of that name is in scope: it reserves
            // no name (std::regex's variant `Group`; core.md R-Held clause 11).
            if let [one] = &path[..]
                && one.name == "Group"
                && args.is_empty()
                && reg.is_none()
                && !env.names_item(one.span.file, one)
            {
                return Ty::Group;
            }
            // A name no scope resolves is left to Core W (W-Name), unless std or a loaded
            // module declares it: then it is reported here, once per file, naming its `use`
            // when nothing of that name is in scope (`Env::unresolved`).
            if let [one] = &path[..]
                && !env.scope.names_own_item(one.span.file, &one.name)
                && !env.scope.is_prelude(&one.name)
                && env.has_import(one)
                && env.lookup_in_file(one.span.file, one).is_none()
            {
                env.unresolved(one, format!("unknown type `{}`", one.name));
                return Ty::Error;
            }
            // A type named after an item a rejected program's lowering left out, which no item
            // of the file's module declares or imports, poisons the declaration naming it
            // (surface.md §1 "Errors of every phase"): Core W would report it unknown, an error
            // only the poison makes. A prelude name does not count: a struct removed for
            // clashing with one (`struct Reactor`) still names the struct its author wrote.
            if let Some(last) = path.last()
                && env.scope.is_removed(&last.name)
                && !env.scope.names_own_item(last.span.file, &last.name)
            {
                env.err(
                    SRule::Name,
                    last.span,
                    format!("unknown type `{}`", last.name),
                );
                return Ty::Error;
            }
            let Some(ident) = env.resolve_item_path(path) else {
                return Ty::Error;
            };
            let name = ident.name;
            if env.decls.named_row(&name).is_some()
                && let [module @ .., last] = &path[..]
            {
                let q = ast::QualName {
                    module: module.to_vec(),
                    name: last.clone(),
                };
                env.unknown_qual(last.span.file, &q, "type", "");
                return Ty::Error;
            }
            let lowered_args: Vec<Ty> = args.iter().map(|a| lower_ty(env, a, sc)).collect();
            let home = reg.or_else(|| (env.decls.is_homed(&name)).then(|| sc.region.to_string()));
            Ty::Named(name.into(), home.map(Into::into), lowered_args)
        }
        ast::TyKind::Box(inner, reg) => {
            if let ast::TyKind::DynFn {
                mutable,
                params,
                ret,
                row,
                borrows,
            } = &inner.kind
            {
                // Unwritten, a boxed closure's region is the holder's `home` in a field, `_` in
                // a signature (surface.md §4).
                let r = sc.slot(reg);
                let (ret, flags) = (ret.as_deref(), (None, true, None));
                let f = lower_fn_ty(env, &[], params, ret, row, None, flags, sc);
                let holds = DynHolds::of(*borrows);
                return Ty::Dyn(r, Mutability::of(*mutable), holds, Box::new(f));
            }
            let r = sc.slot(reg);
            let inner_ty = lower_ty(env, inner, sc.in_region(&r));
            Ty::Boxed(r, Box::new(inner_ty))
        }
        ast::TyKind::Ref(inner, reg) => {
            let r = sc.slot(reg);
            let inner_ty = lower_ty(env, inner, sc.in_region(&r));
            Ty::RRef(r, Box::new(inner_ty))
        }
        ast::TyKind::Gen(inner, reg) => {
            let r = sc.slot(reg);
            let inner_ty = lower_ty(env, inner, sc.in_region(&r));
            Ty::Gen(r, Box::new(inner_ty))
        }
        ast::TyKind::Mem(reg) => Ty::Mem(sc.slot(reg)),
        ast::TyKind::Ptr(inner, reg) => {
            let r = sc.slot(reg);
            let inner_ty = lower_ty(env, inner, sc.in_region(&r));
            Ty::Ptr(r, Box::new(inner_ty))
        }
        ast::TyKind::Borrow {
            mutable,
            ty: inner,
            origins,
        } => {
            let value = |t: &FactTerm| FactTerm {
                path: (t.path.iter().enumerate())
                    .map(|(i, s)| if i == 0 { (sc.value)(s) } else { s.clone() })
                    .collect(),
                ..t.clone()
            };
            let origs = origins.as_ref().map(|os| {
                os.iter()
                    .map(|o| OriginPath {
                        path: (o.path.iter().enumerate())
                            .map(|(i, id)| match i {
                                0 => (sc.value)(&id.name),
                                _ => id.name.clone(),
                            })
                            .collect(),
                        range: o.range.as_ref().map(|(lo, hi)| (value(lo), value(hi))),
                    })
                    .collect()
            });
            let inner_ty = match &inner.kind {
                // `&[T]`, `&mut [T]`: Core W's region-free `Slice T`, which lives where the
                // borrow's origins say (R-Array).
                ast::TyKind::Array(elem, None) => Ty::Slice(Box::new(lower_ty(env, elem, sc))),
                _ => lower_ty(env, inner, sc),
            };
            Ty::Borrow(Mutability::of(*mutable), Box::new(inner_ty), origs)
        }
        ast::TyKind::Rc(count, inner, reg) => {
            let r = sc.slot(reg);
            let inner_ty = lower_ty(env, inner, sc.in_region(&r));
            Ty::Rc(*count, r, Box::new(inner_ty))
        }
        ast::TyKind::Atomic(inner) => Ty::Atomic(Box::new(lower_ty(env, inner, sc))),
        ast::TyKind::Mutex(inner) => Ty::Mutex(Box::new(lower_ty(env, inner, sc))),
        ast::TyKind::Cont(inner, k) => Ty::Cont(Box::new(lower_ty(env, inner, sc)), *k),
        ast::TyKind::Queue(inner, k) => Ty::Queue(Box::new(lower_ty(env, inner, sc)), *k),
        ast::TyKind::Slots(inner, k) => Ty::Slots(Box::new(lower_ty(env, inner, sc)), *k),
        ast::TyKind::Tracked(ts) => Ty::Owner(
            RegionClass::Tracked,
            None,
            ts.iter()
                .map(|t| lower_ty(env, t, sc.in_region(HOME)))
                .collect(),
        ),
        ast::TyKind::Pool(ts) => Ty::Owner(
            RegionClass::Pool,
            None,
            ts.iter()
                .map(|t| lower_ty(env, t, sc.in_region(HOME)))
                .collect(),
        ),
        ast::TyKind::Fn {
            rparams,
            params,
            ret,
            row,
            limit,
            portable,
            closed,
        } => Ty::Fn(Box::new(lower_fn_ty(
            env,
            rparams,
            params,
            ret.as_deref(),
            row,
            limit.as_ref(),
            (*portable, false, closed.then_some(ty.span)),
            sc,
        ))),
        ast::TyKind::DynFn { mutable, .. } => {
            let f = if *mutable { "FnMut" } else { "Fn" };
            env.err(
                SRule::Type,
                ty.span,
                format!("`dyn {f}(…)` is unsized: write `Box<dyn {f}(…)>`"),
            );
            Ty::Error
        }
    }
}

/// A written function type's shape: `fn(τ̄) -> τ with row` or the `dyn Fn(…)` of a `Box`. In a
/// boxed closure's (`elide`), each borrowed parameter's unwritten regions are one fresh binder
/// of the type, `&Box<T>` reading `for<__r1: region> … &Box[__r1] T` as Rust's `for<'a>`, so a
/// call hands it a borrow from anywhere (surface.md §4, R-Dyn clause 6). `closed`: the type's
/// span when its limit slot is closed (`ast::TyKind::Fn::closed`), which a fix writing `within`
/// parenthesises.
#[allow(clippy::too_many_arguments)]
fn lower_fn_ty(
    env: &mut Env,
    rparams: &[ast::Ident],
    params: &[ast::Ty],
    ret: Option<&ast::Ty>,
    row: &[ast::RowAtom],
    limit: Option<&ast::BoundExpr>,
    (portable, elide, closed): (Option<Span>, bool, Option<Span>),
    sc: TyScope<'_>,
) -> FnTy {
    let mut rps = Vec::new();
    let mut taken = HashSet::new();
    for rp in rparams {
        taken.insert(rp.name.clone());
        rps.push(rp.name.clone());
    }
    // In a field, an unwritten region of the row (`with Alloc`) is the holder's `home`, as
    // the field's other unwritten regions are: `_` names no region there (design.md 4.5).
    let unwritten = sc.unwritten;
    let sc = sc.in_region(AMBIENT);
    let site = match elide {
        true => RowSite::Dyn,
        false => RowSite::FnType(LimitSlot {
            within: limit.map(|b| b.span),
            portable,
            paren_ret: closed,
        }),
    };
    let (mut caps, _) = lower_row(env, row, sc, &mut taken, site);
    if unwritten == HOME {
        for c in caps.iter_mut() {
            if c.region.is_none() && Env::is_region_effect(&c.effect) {
                c.region = Some(HOME.to_string());
            }
        }
    }
    let mut ps = Vec::with_capacity(params.len());
    let mut elided = Vec::new();
    for (i, p) in params.iter().enumerate() {
        if !(elide && matches!(p.kind, ast::TyKind::Borrow { .. })) {
            ps.push(lower_ty(env, p, sc));
            continue;
        }
        let binder = crate::syntax::elided_region(i + 1);
        let t = lower_ty(env, p, sc.elided_in(&binder));
        let mut named = Vec::new();
        t.regions(&mut named);
        if named.contains(&binder) {
            elided.push(binder);
        }
        ps.push(t);
    }
    // As Rust's elision, a borrowed result takes the one binder the parameters elide.
    let ret_ty = match (ret, &elided[..]) {
        (Some(r), [one]) if matches!(r.kind, ast::TyKind::Borrow { .. }) => {
            lower_ty(env, r, sc.elided_in(one))
        }
        (Some(r), _) => lower_ty(env, r, sc),
        (None, _) => Ty::Unit,
    };
    rps.extend(elided);
    FnTy {
        rparams: rps,
        caps,
        params: ps,
        ret: ret_ty,
        limit: limit.map(|b| lower_bound_expr(env, b)),
        portable: portable.is_some(),
    }
}
