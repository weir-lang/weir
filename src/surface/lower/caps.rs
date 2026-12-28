//! Capability scope stack and lexical resolution (surface.md §7).

use std::collections::{HashMap, HashSet};

use super::super::{SRule, SurfaceError};
use super::env::Env;
use super::ity::{ICapParam, IRegion, ITy, fmt_ieffect};
use crate::syntax::RootEffect;
use crate::syntax::{AMBIENT, CapArg, CapArgKind, CapParam, RegionCap, Span};

/// What a capability in scope is a capability of.
#[derive(Clone, Debug, PartialEq)]
pub enum CapEffect {
    /// A root effect of the prelude (`Alloc`, `Free`, `Lock`, `Panic`, …).
    Root(RootEffect),
    /// Any other effect, by its Core W name.
    Declared(String),
}

impl CapEffect {
    pub fn of(name: &str) -> Self {
        RootEffect::from_name(name)
            .map_or_else(|| CapEffect::Declared(name.to_string()), CapEffect::Root)
    }

    /// The effect's Core W name.
    pub fn name(&self) -> &str {
        match self {
            CapEffect::Root(r) => r.name(),
            CapEffect::Declared(n) => n,
        }
    }
}

#[derive(Clone, Debug)]
pub struct CapEntry {
    /// How this capability is passed in Core W (`c`, `__h1`, `s.alloc`, `s.free`).
    pub arg_kind: CapArgKind,
    /// How this capability is named in a perform `c.op(...)` (`None` for `s.alloc`/`s.free`).
    pub name: Option<String>,
    pub effect: CapEffect,
    /// Effect type arguments (with defaults filled; may contain unification variables).
    pub args: Vec<ITy>,
    /// For `Alloc` and `Free`: the region it serves (`_`, `heap`, a region parameter or owner name).
    pub region: Option<String>,
    /// If this entry comes from a region owner local `s` (`s.free`), the local's name so moves can disable it.
    pub owner_local: Option<String>,
    /// The written binder of a named capability (its declaring identifier), for navigation.
    pub binder: Option<Span>,
    /// The `with` that installs it; of a capability in the row of a closure passed for an `Fn`
    /// bound, the instance of the one it stands for.
    pub from: CapFrom,
}

/// Where a capability comes from (`CapEntry::instance`).
#[derive(Clone, Debug)]
pub enum CapFrom {
    /// The body is given it: a parameter, or an owner's.
    Given,
    With(Span),
    Stands(Instance),
}

/// Which capability one is: the name Core W passes it by and the `with` that installs it.
pub type Instance = (CapArgKind, Option<Span>);

/// Where a capability is in a `CapScope`: its frame, and its place in the frame.
type Slot = (u32, u32);

/// An index of a `CapScope` a capability is filed in.
#[derive(Clone, Copy, Debug)]
enum Filing {
    /// By each effect it provides (`CapScope::providing`).
    Provides,
    /// By its own effect (`CapScope::performing`).
    Of,
    /// By the name a perform names it by (`CapScope::lookup_by_name`).
    Named,
    /// By the name Core W passes it by, where that is another (`CapScope::passed_as`).
    Renamed,
}

impl CapEntry {
    /// Which capability it is, seen through the rows of the closures around.
    pub fn instance(&self) -> Instance {
        match &self.from {
            CapFrom::Given => (self.arg_kind.clone(), None),
            CapFrom::With(at) => (self.arg_kind.clone(), Some(*at)),
            CapFrom::Stands(i) => i.clone(),
        }
    }

    /// Whether Core W passes it as `core`.
    fn is_passed_as(&self, core: &str) -> bool {
        matches!(&self.arg_kind, CapArgKind::Name(n) if n == core)
    }
}

/// Tracks capabilities in scope, ambient region, and moved region owner locals.
#[derive(Clone, Default)]
pub struct CapScope {
    /// Scope frames; each frame has a list of capabilities bound in it (innermost last).
    frames: Vec<Vec<CapEntry>>,
    /// Per frame, where the filings of its capabilities start in `filed`.
    frame_filed: Vec<usize>,
    /// The capabilities by each effect they provide, by their own effect and by name,
    /// outermost first: a capability is bound in the innermost frame, so each list is in the
    /// order `frames` holds them.
    provides: HashMap<String, Vec<Slot>>,
    of: HashMap<String, Vec<Slot>>,
    named: HashMap<String, Vec<Slot>>,
    /// Those whose Core W name is not the written one, by it (`BodyLowerer::unshadowed_cap`).
    renamed: HashMap<String, Vec<Slot>>,
    /// Every filing of a capability in scope, in binding order, for `pop_frame` to undo.
    filed: Vec<(Filing, String)>,
    /// Stack of active region owners from `with s { … }` in the current body.
    pub active_regions: Vec<String>,
    /// Region owner locals in the current body (`Arena`, `Tracked`, `Pool`).
    pub owners: HashSet<String>,
    /// Region owner locals that have been moved along the current path.
    moved_owners: HashSet<String>,
}

/// The region owners moved along one path: saved before a branch, restored or joined after it.
#[derive(Clone, Debug, Default)]
pub struct Moved(HashSet<String>);

impl CapScope {
    pub fn new() -> Self {
        CapScope {
            frames: vec![Vec::new()],
            frame_filed: vec![0],
            ..CapScope::default()
        }
    }

    /// The scope of the body of a closure passed for an `Fn` bound: no capability, and the
    /// ambient region here.
    pub fn enclosed(&self) -> Self {
        CapScope {
            active_regions: self.active_regions.last().into_iter().cloned().collect(),
            ..CapScope::new()
        }
    }

    /// The region the innermost capability that allocates serves, else the innermost that
    /// frees; `None` with neither.
    pub fn served_region(&self) -> Option<&str> {
        let of = |e: RootEffect| self.of_effect(e.name()).next();
        of(RootEffect::Alloc)
            .or_else(|| of(RootEffect::Free))
            .and_then(|c| c.region.as_deref())
    }

    /// The region a callee's row takes its `effect` for, an `Alloc` or a `Free`, where no
    /// capability of it serves the ambient region: what a closure written here allocates in, so
    /// the row of one handed to an adapter in a function `with Alloc in r` is `r`'s.
    pub fn served_apart(&self, effect: &str) -> Option<&str> {
        let ambient = self.ambient_region();
        let here = |c: &CapEntry| c.region.as_deref() == Some(ambient);
        if !Env::is_region_effect(effect) || self.providing(effect).any(here) {
            return None;
        }
        self.served_region()
    }

    pub fn push_frame(&mut self) {
        self.frames.push(Vec::new());
        self.frame_filed.push(self.filed.len());
    }

    pub fn pop_frame(&mut self) {
        self.frames.pop();
        let from = self.frame_filed.pop().unwrap_or(0);
        for (filing, key) in self.filed.drain(from..) {
            let index = match filing {
                Filing::Provides => &mut self.provides,
                Filing::Of => &mut self.of,
                Filing::Named => &mut self.named,
                Filing::Renamed => &mut self.renamed,
            };
            if let Some(slots) = index.get_mut(&key) {
                slots.pop();
                if slots.is_empty() {
                    index.remove(&key);
                }
            }
        }
    }

    /// Binds `entry` in the innermost frame, filed by each effect its effect includes
    /// (`env.includes`), its effect, and its names.
    pub fn bind(&mut self, env: &Env, entry: CapEntry) {
        let frame = self.frames.len() - 1;
        let at = self.frames.last().expect("cap frame").len();
        let slot = (frame as u32, at as u32);
        let mut file = |filing: Filing, key: &str| {
            let index = match filing {
                Filing::Provides => &mut self.provides,
                Filing::Of => &mut self.of,
                Filing::Named => &mut self.named,
                Filing::Renamed => &mut self.renamed,
            };
            index.entry(key.to_string()).or_default().push(slot);
            self.filed.push((filing, key.to_string()));
        };
        // What `env.includes(effect, e)` holds of: the effect and the parents it reaches.
        let mut reached: Vec<&str> = vec![entry.effect.name()];
        let mut next = 0;
        while let Some(&e) = reached.get(next) {
            next += 1;
            for p in env.decls.effect(e).map_or(&[][..], |d| &d.parents[..]) {
                if !reached.contains(&p.name.as_str()) {
                    reached.push(&p.name);
                }
            }
        }
        reached.iter().for_each(|e| file(Filing::Provides, e));
        file(Filing::Of, entry.effect.name());
        if let Some(name) = &entry.name {
            file(Filing::Named, name);
        }
        if let CapArgKind::Name(core) = &entry.arg_kind
            && entry.name.as_ref() != Some(core)
        {
            file(Filing::Renamed, core);
        }
        self.frames.last_mut().expect("cap frame").push(entry);
    }

    /// The live capabilities at `slots`, innermost first.
    fn live_at<'s>(&'s self, slots: Option<&'s Vec<Slot>>) -> impl Iterator<Item = &'s CapEntry> {
        let moved = &self.moved_owners;
        (slots.into_iter().flatten().rev())
            .map(|&(f, i)| &self.frames[f as usize][i as usize])
            .filter(move |c| c.owner_local.as_ref().is_none_or(|o| !moved.contains(o)))
    }

    /// The live capabilities providing `effect` (`env.includes(c.effect, effect)`), innermost
    /// first.
    pub fn providing(&self, effect: &str) -> impl Iterator<Item = &CapEntry> {
        self.live_at(self.provides.get(effect))
    }

    /// The live capabilities of `effect` itself, innermost first.
    pub fn of_effect(&self, effect: &str) -> impl Iterator<Item = &CapEntry> {
        self.live_at(self.of.get(effect))
    }

    /// The live capabilities whose effect declares op `op` (`env.effects_declaring`), innermost
    /// first.
    pub fn performing(&self, env: &Env, op: &str) -> Vec<&CapEntry> {
        let mut slots: Vec<Slot> = (env.decls.effects_declaring(op))
            .filter_map(|e| self.of.get(e))
            .flatten()
            .copied()
            .collect();
        slots.sort_unstable_by(|a, b| b.cmp(a));
        let moved = &self.moved_owners;
        (slots.iter())
            .map(|&(f, i)| &self.frames[f as usize][i as usize])
            .filter(|c| c.owner_local.as_ref().is_none_or(|o| !moved.contains(o)))
            .collect()
    }

    /// Binds a region owner local `s`: provides `Free` serving `s` as `s.free` while not moved.
    pub fn bind_owner(&mut self, env: &Env, name: &str) {
        self.owners.insert(name.to_string());
        self.moved_owners.remove(name);
        self.bind(
            env,
            CapEntry {
                arg_kind: CapArgKind::Region(name.to_string(), RegionCap::Free),
                name: None,
                effect: CapEffect::Root(RootEffect::Free),
                args: Vec::new(),
                region: Some(name.to_string()),
                owner_local: Some(name.to_string()),
                binder: None,
                from: CapFrom::Given,
            },
        );
    }

    pub fn mark_moved(&mut self, name: &str) {
        if self.owners.contains(name) {
            self.moved_owners.insert(name.to_string());
        }
    }

    pub fn mark_reinit(&mut self, name: &str) {
        self.moved_owners.remove(name);
    }

    /// The owners moved along the current path, to restore or join later.
    pub fn moved(&self) -> Moved {
        Moved(self.moved_owners.clone())
    }

    /// Back to the path `m` was taken on.
    pub fn restore(&mut self, m: Moved) {
        self.moved_owners = m.0;
    }

    /// Ends a branch: back to `saved`, returning what the branch had moved.
    pub fn end_branch(&mut self, saved: Moved) -> Moved {
        Moved(std::mem::replace(&mut self.moved_owners, saved.0))
    }

    /// Joins a branch's moves into the current path: an owner moved on either is moved.
    pub fn join(&mut self, branch: Moved) {
        self.moved_owners.extend(branch.0);
    }

    /// Adds the current path's moves to `union`, the moves of every branch so far.
    pub fn join_into(&self, union: &mut Moved) {
        union.0.extend(self.moved_owners.iter().cloned());
    }

    /// Binds `with s { … }` activation: provides `Alloc` serving `s` as `s.alloc` and sets ambient region to `s`.
    pub fn push_activation(&mut self, env: &Env, owner: &str, at: Span) {
        self.push_frame();
        self.active_regions.push(owner.to_string());
        self.bind(
            env,
            CapEntry {
                arg_kind: CapArgKind::Region(owner.to_string(), RegionCap::Alloc),
                name: None,
                effect: CapEffect::Root(RootEffect::Alloc),
                args: Vec::new(),
                region: Some(owner.to_string()),
                owner_local: Some(owner.to_string()),
                binder: None,
                from: CapFrom::With(at),
            },
        );
    }

    pub fn pop_activation(&mut self) {
        self.active_regions.pop();
        self.pop_frame();
    }

    /// The ambient region at this point (surface.md §7):
    /// the region of the innermost activation `with s { … }` in the same body, else `_`.
    pub fn ambient_region(&self) -> &str {
        self.active_regions.last().map_or(AMBIENT, |s| s.as_str())
    }

    /// Iterates live capabilities in scope, innermost first.
    pub fn iter_live(&self) -> impl Iterator<Item = &CapEntry> {
        let moved = &self.moved_owners;
        self.frames
            .iter()
            .rev()
            .flat_map(|f| f.iter().rev())
            .filter(move |c| c.owner_local.as_ref().is_none_or(|o| !moved.contains(o)))
    }

    /// The innermost live capability written `name`. How Core W names it is its `arg_kind`.
    pub fn lookup_by_name(&self, name: &str) -> Option<&CapEntry> {
        self.live_at(self.named.get(name)).next()
    }

    /// The live capability Core W passes as `core`, the innermost of them.
    pub fn passed_as(&self, core: &str) -> Option<&CapEntry> {
        (self.live_at(self.named.get(core)))
            .chain(self.live_at(self.renamed.get(core)))
            .find(|c| c.is_passed_as(core))
    }

    /// Whether `a`, a capability in scope, is bound in a frame inside `b`'s.
    pub fn is_inside(&self, a: &CapEntry, b: &CapEntry) -> bool {
        let frame = |of: &CapEntry| {
            (self.frames.iter()).rposition(|f| f.iter().any(|c| c.arg_kind == of.arg_kind))
        };
        frame(a) > frame(b)
    }

    pub fn is_owner(&self, name: &str) -> bool {
        self.owners.contains(name)
    }

    /// Whether a capability of `effect`, which takes no arguments and serves no region, is in
    /// scope: `resolve_cap_param` would resolve it.
    pub fn has(&self, effect: RootEffect) -> bool {
        self.providing(effect.name())
            .any(|c| c.effect == CapEffect::Root(effect) && c.args.is_empty())
    }

    /// Binds a list of `CapParam`s into the current frame (for a function, handler, drop glue, or closure).
    pub fn bind_cap_params(&mut self, env: &Env, caps: &[CapParam]) {
        for cp in caps {
            let args = cp
                .effect_args
                .iter()
                .map(|(t, _)| ITy::from_ty(t))
                .collect();
            self.bind_param(
                env,
                (&cp.name, &cp.name),
                &cp.effect,
                args,
                cp.region.as_deref(),
                cp.binder,
            );
        }
    }

    /// Binds a closure's capabilities, each passed in Core W as `caps[i].name` and written
    /// `surface[i]` (`unshadowed_cap`).
    pub fn bind_icap_params(
        &mut self,
        env: &Env,
        caps: &[ICapParam],
        surface: &[String],
        binders: &[Option<Span>],
    ) {
        for (i, cp) in caps.iter().enumerate() {
            let args = cp.effect_args.iter().map(|(t, _)| t.clone()).collect();
            let region = match &cp.region {
                Some(IRegion::Named(r)) => Some(r.as_str()),
                _ => None,
            };
            let binder = binders.get(i).copied().flatten();
            let names = (cp.name.as_str(), surface[i].as_str());
            self.bind_param(env, names, &cp.effect, args, region, binder);
        }
    }

    /// Binds the capability parameter `name: effect<args>[region]`, `names` its Core W name and
    /// the name it is written by.
    fn bind_param(
        &mut self,
        env: &Env,
        (core, name): (&str, &str),
        effect: &str,
        args: Vec<ITy>,
        region: Option<&str>,
        binder: Option<Span>,
    ) {
        let effect = CapEffect::of(effect);
        let region = matches!(effect, CapEffect::Root(r) if r.serves_region())
            .then(|| region.unwrap_or(AMBIENT).to_string());
        self.bind(
            env,
            CapEntry {
                arg_kind: CapArgKind::Name(core.to_string()),
                name: Some(name.to_string()),
                args: env.decls.effect_iargs(effect.name(), args),
                effect,
                region,
                owner_local: None,
                binder,
                from: CapFrom::Given,
            },
        );
    }
}

/// A bare op that does not resolve, and, when no capability in scope declares it, the one effect
/// that does (none if several do, or none is declared).
pub struct BareOpError {
    pub err: Box<SurfaceError>,
    pub provider: Option<String>,
}

/// Resolves bare `op(args)` per surface.md §7:
/// `c` is the innermost capability in scope whose effect declares `op`;
/// when a capability of a different effect instance that also declares `op` is in scope,
/// reports `S-Cap` ambiguity.
/// Returns `Ok(Some(cap_entry))` if `op` is an op in scope, `Ok(None)` if no capability in scope declares `op`,
/// or `Err` if ambiguous or if `op` is an op of a known effect not in scope.
pub fn resolve_bare_op(
    env: &Env,
    scope: &CapScope,
    op: &str,
    span: Span,
    resolve_ty: &dyn Fn(&ITy) -> ITy,
) -> Result<Option<CapEntry>, BareOpError> {
    let mut found: Option<CapEntry> = None;
    for c in scope.performing(env, op) {
        let resolved_args: Vec<ITy> = c.args.iter().map(resolve_ty).collect();
        match &found {
            None => {
                let mut entry = c.clone();
                entry.args = resolved_args;
                found = Some(entry);
            }
            Some(first) => {
                // Same effect instance?
                let same_instance = first.effect == c.effect
                    && ITy::same_up_to_regions(&first.args, &resolved_args);
                if !same_instance {
                    return Err(BareOpError {
                        err: Box::new(SurfaceError::new(
                            SRule::Cap,
                            span,
                            format!(
                                "bare op `{op}` is ambiguous between `{}` and `{}`; name the capability (`c.{op}(…)`)",
                                fmt_ieffect(first.effect.name(), &first.args),
                                fmt_ieffect(c.effect.name(), &resolved_args),
                            ),
                        )),
                        provider: None,
                    });
                }
            }
        }
    }
    if found.is_some() {
        return Ok(found);
    }
    // Check if any declared effect has an op named `op`.
    let mut declaring = (env.decls.effects()).filter(|e| e.ops.iter().any(|o| o.name == op));
    let first = declaring.next().map(|e| e.name.clone());
    let unique = declaring.next().is_none();
    if first.is_some() {
        Err(BareOpError {
            err: Box::new(SurfaceError::new(
                SRule::Cap,
                span,
                format!("no capability in scope provides op `{op}`"),
            )),
            provider: first.filter(|_| unique),
        })
    } else {
        Ok(None)
    }
}

/// Resolves a single required capability parameter `p: E<args>[r]` from `scope` (surface.md §7).
pub fn resolve_cap_param(
    scope: &CapScope,
    effect: &str,
    want_args: &[ITy],
    want_region: Option<&str>,
    callee_rparams: &[String],
    span: Span,
    unify_args: &mut dyn FnMut(&[ITy], &[ITy]) -> bool,
) -> Result<CapArg, SurfaceError> {
    let target_region: Option<&str> = if Env::is_region_effect(effect) {
        let r = want_region.unwrap_or(AMBIENT);
        if r == AMBIENT || callee_rparams.iter().any(|rp| rp == r) {
            Some(scope.ambient_region())
        } else {
            Some(r)
        }
    } else {
        None
    };

    // A capability provides the effects its effect includes: an `Alloc` is also its region's
    // `Free` (`effect Alloc : Free`, design decision 52), a `Tasks : Clock` a `Clock`.
    for c in scope.providing(effect) {
        if let Some(tr) = target_region
            && c.region.as_deref() != Some(tr)
        {
            continue;
        }
        if c.args.len() != want_args.len() {
            continue;
        }
        if unify_args(want_args, &c.args) {
            return Ok(CapArg {
                kind: c.arg_kind.clone(),
                span,
            });
        }
    }

    let eff_str = fmt_ieffect(effect, want_args);
    let msg = match target_region {
        Some(r) if r != AMBIENT => {
            format!("no `{eff_str}` capability serving region `{r}` in scope")
        }
        // `s.next()` asks a `&[T]` for an iterator, which none serves in scope: name what does
        // iterate.
        _ if effect.split("__").next() == Some("Iterator")
            && want_args.iter().any(
                |t| matches!(t, ITy::Borrow(_, inner, _) if matches!(**inner, ITy::Slice(_))),
            ) =>
        {
            format!(
                "no `{eff_str}` capability in scope: a slice is no iterator; loop over it, `for x in s`, or make an iterator of it, `s.iter()`"
            )
        }
        _ => format!("no `{eff_str}` capability in scope"),
    };
    Err(SurfaceError::new(SRule::Cap, span, msg))
}
