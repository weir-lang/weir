//! Calls: capability resolution, arguments, closures, functions, externs and ops.

use super::carrier::{ChargedBy, Extent, Held};
use super::edges::OWNER_UNSEEN;
use super::holders::PosKind;
use super::loanstate::{LoanPlace, Receiver, Route};
use super::places::{Landing, RegionStore};
use super::raw::lent_msg;
use super::targets::Taken;

use super::carrier::{Handed, Run};
use super::*;
use crate::bound::Bound;

/// Whether `check_args` checks argument types against the parameters.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ArgTypes {
    Checked,
    Deferred,
    /// Nothing is known of the parameter types before the arguments are evaluated: they are
    /// neither expected nor checked, and the parameters only count the arguments.
    Unknown,
}

/// What a call fixed of its callee's region slots before its arguments are typed
/// (`deferred_expected`): whether the parameter types are a signature's, in the callee's terms
/// (a function's or a handler's, never a closure's), each slot its capabilities fixed, with the
/// region, the callee's region parameters, and the region each slot has in the call's expected
/// result type; and whether R-EntryFact's facts are taken as the arguments are checked
/// (`settle`, `Args::settled`).
#[derive(Clone, Copy)]
pub(super) struct Seed<'a> {
    pub(super) signature: bool,
    pub(super) pairs: &'a [(String, String)],
    pub(super) rparams: &'a [String],
    pub(super) wanted: &'a [(String, String)],
    pub(super) settle: bool,
    /// Whether what takes the arguments declares result facts, which read the lengths of the views
    /// passed (`Args::lens`).
    pub(super) ensures: bool,
    /// For a perform, on the instance it is handed: whether its clause may run code an argument
    /// holds, and per argument whether it sees its state written then (`state_seen`).
    pub(super) perform: Option<(bool, &'a [bool])>,
    /// The callback parameters, by index, whose closure runs beside and inside no release or
    /// allocation of the receiving code's (`runs_apart`).
    pub(super) apart: &'a [bool],
    /// Whether what takes the arguments is a built-in, which locks no mutex it is lent.
    pub(super) lockless: bool,
    /// What it stores of one argument in another (`Args::gains`), where it is seen and answers no
    /// borrow: two it stores nothing of in each other go by R-Loan clause 33.
    pub(super) stored: Option<&'a BTreeMap<usize, BTreeSet<usize>>>,
}

impl Seed<'_> {
    pub(super) const NONE: Seed<'static> = Seed {
        signature: false,
        pairs: &[],
        rparams: &[],
        wanted: &[],
        settle: false,
        ensures: false,
        perform: None,
        apart: &[],
        lockless: false,
        stored: None,
    };
}

/// A closure literal argument as it was checked: each local it captures, with the origins
/// that local holds there, and the number of locals then, from which on a child is one a later
/// argument made (`Checker::beside_later_args`); for a `held` argument, the pending local that
/// holds what its copies borrow until the perform (R-Held clause 4) and, once every argument
/// ran, what it then reached.
pub(super) struct AtLiteral {
    origins: Vec<(usize, BTreeSet<usize>)>,
    locals: usize,
    copies: Option<(usize, BTreeSet<usize>)>,
}

/// Evaluated call arguments, one entry per argument.
#[derive(Default)]
pub(super) struct Args {
    pub(super) eff: Eff,
    pub(super) tys: Vec<Ty>,
    pub(super) closures: Vec<Option<Rc<ClosureSig>>>,
    pub(super) origins: Vec<BTreeSet<usize>>,
    /// Per argument whose value is a closure literal (`literal_value`), its captures as
    /// they are at the literal, where a `held` argument copies its `copy` captures (R-Held
    /// clause 4, `held_args`); `None` for any other argument.
    pub(super) at_literal: Vec<Option<AtLiteral>>,
    /// What a store through each argument may land in: the storage an `&mut` argument points
    /// to (`lent`), else its origins.
    pub(super) holders: Vec<Landed>,
    /// The storage each borrow argument points to as it is checked (`lent_place`), where a
    /// place names it: not the borrows its place is reached through, nor what it holds.
    pub(super) lent: Vec<Option<BTreeSet<usize>>>,
    /// Per argument holding an `&mut` past which others lie, beside another argument or a
    /// capability a borrow may be stored through, the loan of what a borrow of that stored
    /// there lends (`Ctx::kept_loan`).
    pub(super) kept: Vec<Option<usize>>,
    /// Whose continuations each argument holds (R-ContCapture, owners).
    pub(super) owners: Vec<Owner>,
    /// The `&mut` borrow local each argument writes through, whose own shapes a write through
    /// it keeps (`own_writer`).
    pub(super) writers: Vec<Option<usize>>,
    /// R-EntryFact clause 3's facts at a call, under `Seed::settle`: the facts and the number of
    /// ghost terms where the arguments after the last one whose evaluation may write begin, and
    /// the first of those arguments.
    pub(super) settled: Option<(super::factstate::Facts, usize, usize)>,
    /// Under `Seed::ensures`, per argument, a view's length where it was evaluated, when a later
    /// argument may write (`passed_len`): no write changes the view that was passed.
    pub(super) lens: Vec<Option<super::factstate::Affine>>,
    /// Whether the code the arguments are handed to may lock a mutex they reach and store into
    /// its payload (R-Store clause 4): a callee supplied a `Lock` capability or one of
    /// an effect whose clauses this call does not see, a closure called by name, an op's
    /// clause; never a built-in or a callback, which stores no borrow (W-ClosureBorrow).
    pub(super) locks: bool,
    /// Per argument, the arguments what it points to may come to borrow, where the callee's
    /// summary says (`InstSummary::gains`); a missing one may come to hold anything handed.
    pub(super) gains: BTreeMap<usize, BTreeSet<usize>>,
}

/// Per argument, what a call's write-back reads: types, holders, origins and lent storage.
type WriteBack<'a> = (
    &'a [Ty],
    &'a [Landed],
    &'a [BTreeSet<usize>],
    &'a [Option<BTreeSet<usize>>],
);

/// Per parameter, what a call's checks read of its callee: types, footprints, and whether it
/// keeps every shape behind each `&mut` parameter (R-Footprint).
type Footed<'a> = (&'a [Ty], &'a [&'a Footprint], &'a [bool]);

/// What a call or `with` instantiates (`Checker::instantiate`): its type arguments, checked
/// (`None` when their number is wrong), their substitution, what destroying them runs here, and
/// whether they and the capabilities matched the parameters.
type Inst = (Option<Vec<Ty>>, Vec<(String, Ty)>, Reach, bool);

/// How R-Home's diagnostics name a callee (`home_fix`): its name, and how a fix of `_` reads.
type Words<'a> = (&'a str, &'a dyn Fn(&str) -> String);

impl Args {
    /// The arguments' own origins, together. Code run on them (a callee, a clause, a built-in
    /// that reads through them) hands out more: what they reach at the call (`reach_atoms`).
    pub(super) fn all_origins(&self) -> BTreeSet<usize> {
        self.origins.iter().flatten().copied().collect()
    }

    /// The arguments as code is handed them (`ArgParts`).
    pub(super) fn parts(&self) -> ArgParts<'_> {
        (&self.closures, &self.tys, &self.origins)
    }
}

/// The body a call of a `fn` value runs (`Checker::fn_value_call`).
#[derive(Clone, Copy)]
enum Body<'e> {
    /// One this code does not see: a callback parameter's closure, a `dyn` box's literal.
    Unseen,
    /// A closure literal's, run at the call with effect `run`; `made` is the literal's own
    /// effect, held where the closure met its type.
    Ran { run: &'e Eff, made: &'e Eff },
}

/// The capabilities a call of a bounded callee supplies (`Checker::bound_supply`): its
/// capability parameters, what each is given, and each one's published bound.
type SuppliedCaps<'a> = (&'a [CapParam], &'a [CapInfo], &'a [CapBound]);

/// Atoms as a report lists them, each once: a capability's own atom and the same atom in its
/// clause row print alike (R-BoundSupply's "its atom and clause row").
pub(super) fn atom_list<'a>(atoms: impl IntoIterator<Item = &'a Atom>) -> String {
    let mut listed = Vec::new();
    for a in atoms {
        let a = a.to_string();
        if !listed.contains(&a) {
            listed.push(a);
        }
    }
    listed.join(", ")
}

/// The storage one thing a use hands on reaches and writes (R-Spawn's handing check): locals
/// and dependency nodes, and regions, whose storage handles reach.
#[derive(Default)]
struct Foot {
    reach: BTreeSet<usize>,
    writes: BTreeSet<usize>,
    regions: BTreeSet<Storage>,
    puts: BTreeSet<Storage>,
    /// What a closure writes through its captures in regions its own parameters' types name too:
    /// no other argument meets it, since the receiving code sees that one's type name them, but
    /// an instance's state does, in regions of its handler's own.
    beside_state: BTreeSet<Storage>,
    /// Those of `puts` the receiving code sees beside whatever parameter's type names them.
    seen: BTreeSet<Storage>,
}

/// Outer locals and dependency nodes a closure sees, re-indexed into its context: `locals` are
/// the body's copies until `inner_ctx` hands them over.
#[derive(Default)]
struct Captures {
    to_inner: BTreeMap<usize, usize>,
    to_outer: Vec<usize>,
    locals: Vec<LocalInfo>,
}

impl Captures {
    /// The inner id of outer node `o`, if the closure captured it.
    fn inner(&self, o: usize) -> Option<usize> {
        self.to_inner.get(&o).copied()
    }

    /// The outer node inner id `n` is the copy of, if `n` is a capture.
    fn outer(&self, n: usize) -> Option<usize> {
        self.to_outer.get(n).copied()
    }

    /// How many nodes the closure captured: inner ids `0..len` are their copies.
    fn len(&self) -> usize {
        self.to_outer.len()
    }

    /// Each capture by inner id, with the outer node it copies.
    fn outers(&self) -> impl Iterator<Item = (usize, &usize)> {
        self.to_outer.iter().enumerate()
    }

    /// The inner id of outer `o`, captured on first use with its ownership on this path. An id
    /// means something only in the context that numbered it: `o` is `ctx`'s, named by the fact
    /// `what` says, and a fact crossing into the body names the copy this returns. An `o` past
    /// `ctx`'s locals is a fact that crossed a closure boundary untranslated (decision 6863).
    fn take(
        &mut self,
        ctx: &Ctx,
        o: usize,
        owned: bool,
        iflow: &mut Flow,
        what: std::fmt::Arguments<'_>,
    ) -> usize {
        if let Some(&nid) = self.to_inner.get(&o) {
            return nid;
        }
        debug_assert!(
            o < ctx.locals.len(),
            "{what} names node {o} of another context: the code the closure is written in has \
             {} locals",
            ctx.locals.len()
        );
        let nid = self.locals.len();
        let mut li = ctx.locals[o].clone();
        li.level = OUTER;
        li.captured = li.kind != LocalKind::SelfState;
        // Copies are numbered as they are taken, so one of an owner that moved may come after
        // the copy of the local it handed its region to, which is still its binder
        // (`Ctx::region_binder`).
        li.handed_on |= (li.region.as_ref())
            .is_some_and(|r| ctx.is_region_binder(o) && ctx.region_binder(r.name()) != Some(o));
        self.locals.push(li);
        iflow.set(nid, owned);
        self.to_inner.insert(o, nid);
        self.to_outer.push(o);
        nid
    }

    /// The context a closure body starts in, one level inside `ctx`'s, once the bindings it
    /// names are taken: takes what else it reaches (`self`'s nodes, the enclosing `with`s
    /// read beside it, what `moves` borrow, every dependency of those, ended loans' nodes) and
    /// renames the enclosing code's facts into it. Names every field of `Ctx`, so a field added
    /// there must say what a closure body sees of it.
    fn inner_ctx(
        &mut self,
        ctx: &Ctx,
        (flow, iflow): (&Flow, &mut Flow),
        moves: &[(usize, &Moved)],
        by_value: bool,
    ) -> Ctx {
        // A borrow of the enclosing handler's state, or of what it borrows, stays one inside.
        let self_state = (ctx.self_state)
            .map(|o| self.take(ctx, o, true, iflow, format_args!("`self`'s state")));
        let self_deps = (ctx.self_deps)
            .map(|o| self.take(ctx, o, true, iflow, format_args!("what `self` borrows")));
        let self_backs = (ctx.self_backs.iter())
            .map(|b| {
                b.map(|o| {
                    self.take(
                        ctx,
                        o,
                        true,
                        iflow,
                        format_args!("a `self` field's stand-in"),
                    )
                })
            })
            .collect();
        // `finally`'s and drop glue's `self` fields are captured as the locals it names are.
        let fields = (ctx.self_fields.iter().flat_map(SelfFields::iter))
            .map(|(f, id)| {
                let nid = self.take(ctx, id, flow.get(id), iflow, format_args!("`self.{f}`"));
                (f.to_string(), nid)
            })
            .collect();
        let self_fields = ctx
            .self_fields
            .as_ref()
            .map(|s| SelfFields::new(fields, s.copied().to_vec()));
        let frame = (ctx.frame).map(|o| {
            self.take(
                ctx,
                o,
                flow.get(o),
                iflow,
                format_args!("the perform site's frame"),
            )
        });
        // So do the instances of the enclosing `with`s that read what their fields borrow
        // beside their bodies (`Captures::beside`).
        for &(o, ..) in &ctx.beside.withs {
            self.take(
                ctx,
                o,
                flow.get(o),
                iflow,
                format_args!("a `with` read beside the body"),
            );
        }
        // What a moved capture borrows is storage outside the closure, as a capture's is.
        for &(id, m) in moves {
            for &x in flow.origins(id) {
                self.take(
                    ctx,
                    x,
                    flow.get(x),
                    iflow,
                    format_args!("what moved `{}` borrows", m.name),
                );
            }
        }
        // Everything the captures depend on comes along, so a dependency of a parameter's
        // referent or an instance is still seen inside (W-ClosureBorrow, R-Escape).
        let mut next = 0;
        while next < self.to_outer.len() {
            let o = self.to_outer[next];
            next += 1;
            let name = &ctx.locals[o].name;
            for &x in flow.origins(o) {
                self.take(
                    ctx,
                    x,
                    flow.get(x),
                    iflow,
                    format_args!("an origin of captured `{name}`"),
                );
            }
        }
        // Inside, a captured closure's literal and storage name the captured copies.
        for l in &mut self.locals {
            if let Some(c) = &l.closure {
                let mapped = c.remap(&|x| self.to_inner.get(&x).copied());
                l.closure = Some(Rc::new(mapped));
            }
        }
        let seen = self.to_outer.len();
        // An ended loan comes along with its dead generation, which diagnostics name it by.
        for (g, l) in &ctx.nodes.loan_gens {
            if self.to_inner.contains_key(g) && !self.to_inner.contains_key(l) {
                self.take(
                    ctx,
                    *l,
                    false,
                    iflow,
                    format_args!("an ended loan's generation"),
                );
            }
        }
        Ctx {
            level: ctx.level.inner(),
            shield: ctx.shield,
            active: ctx.active.clone(),
            // The clause's facts name its nodes: inside, their copies (decision 6863).
            clause: (ctx.clause.as_ref())
                .map(|c| Rc::new(c.remap(&|x| self.to_inner.get(&x).copied()))),
            self_ty: ctx.self_ty.clone(),
            // Calls to the enclosing function's callbacks stay symbolic (R-Envelope).
            callbacks: ctx.callbacks.clone(),
            ghosts: ctx.ghosts.clone(),
            self_state,
            self_deps,
            // Captured as the enclosing code's: a store there is W-ClosureBorrow's.
            self_stands: 0..0,
            self_backs,
            self_fields,
            frame,
            locals: std::mem::take(&mut self.locals),
            // A captured child is a copy of one the enclosing code made.
            has_children: ctx.has_children,
            nodes: ctx.nodes.captured(&self.to_inner, seen),
            beside: self.beside(&ctx.beside),
            // Uninitialised storage stays so inside: the closure may run before code here sets it.
            uninit_captures: (self.to_outer.iter().enumerate())
                .filter(|(_, o)| flow.uninit.contains_key(o))
                .map(|(n, _)| n)
                .collect(),
            // A `dyn` box's body is not the enclosing code's: it hands over no task of it.
            held_out: (!by_value).then(Vec::new),
            handed: (ctx.handed.iter())
                .filter_map(|(n, l)| Some((*self.to_inner.get(n)?, *l)))
                .collect(),
            // Set where the body is checked, after its start guards and scopes.
            closure_stores: None,
            ret_ty: None,
            body_scope: 0,
            // The unit's own hand-out, exit and `resume` judgments read these (R-HandOut, R-Store
            // clause 6, `left_behind`); a closure's stores and result are W-ClosureBorrow's.
            inst_states: BTreeSet::new(),
            inst_nodes: BTreeSet::new(),
            // A Δ_inst instance a closure captured is still apart from what the clause received.
            delta_nodes: (ctx.delta_nodes.iter())
                .filter_map(|x| self.to_inner.get(x).copied())
                .collect(),
            outer_nodes: BTreeSet::new(),
            answer: None,
            out_referents: BTreeMap::new(),
            out_params: None,
            referents: BTreeSet::new(),
            cap_index: BTreeMap::new(),
            unit_caps: ctx.unit_caps.clone(),
            seats: ctx.seats.clone(),
            param_foots: Vec::new(),
            named: None,
            fixed_params: BTreeMap::new(),
            reentry: BTreeSet::new(),
            resume_ty: None,
            resume_eff: Eff::default(),
            own_cap: None,
            resume_site: false,
            resumed: None,
            // The body's own lexical context and findings, from none.
            scopes: Vec::new(),
            layers: Vec::new(),
            guards: Vec::new(),
            locks: Vec::new(),
            withs: Vec::new(),
            // An abort the body takes through a captured capability of an enclosing `with`
            // reaches it with its value, at its answer type; what that borrows is outside.
            answers: (ctx.answers.iter())
                .map(|(l, t, _)| (*l, t.clone(), None))
                .collect(),
            with_scopes: Vec::new(),
            live: Vec::new(),
            pending: Vec::new(),
            unsafe_depth: 0,
            cleanups: Vec::new(),
            loops: Vec::new(),
            block_ends: Vec::new(),
            guard_scope: None,
            guard_lands: false,
            pins: BTreeMap::new(),
            fields: RefCell::default(),
            call_args: BTreeMap::new(),
            builtin_operands: BTreeSet::new(),
            entry_terms: None,
            // A closure's `return` returns from it, which declares no result facts, here and
            // where its body called by name runs in the caller's context (`run_closure_here`).
            ensures: super::factstate::Ensured::default(),
            subjects: BTreeMap::new(),
            subject_lets: BTreeMap::new(),
            literals: BTreeMap::new(),
            literal_lets: BTreeMap::new(),
            destroyed_tparams: BTreeSet::new(),
            stored_tparams: BTreeMap::new(),
            destroy_pools: RefCell::default(),
            pool_glue: RefCell::default(),
            cap_writes: BTreeSet::new(),
            region_writes: BTreeSet::new(),
            raw_writes: false,
            unsafe_code: None,
            unsafe_store: None,
            unfollowed: ctx.unfollowed.clone(),
            region_locals: RefCell::default(),
            escaped: BTreeSet::new(),
        }
    }

    /// What runs beside the code outside, as the closure body sees it, once every node it
    /// needs is taken (the `with` instances were, with what they depend on): the body runs
    /// wherever the closure goes, a callee or a thread it hands it to, while that code runs, and
    /// what it writes or captures there is still that code's (R-Par clause 5, R-Spawn clauses
    /// 19 and 21). What the branches share inside is the closure's copies of the shared nodes.
    fn beside(&self, outer: &Beside) -> Beside {
        let par = outer.par.as_ref().map(|p| {
            let shared = (self.to_outer.iter().enumerate())
                .filter(|&(_, &o)| p.shares(o))
                .map(|(n, _)| n)
                .collect();
            Par::Captured(Rc::new(shared))
        });
        let withs = (outer.withs.iter())
            .map(|&(o, at, branched)| (self.to_inner[&o], at, branched))
            .collect();
        Beside { par, withs }
    }
}

/// R-Home's instantiation of a callee's regions at one call or `with`: each slot fixed so far,
/// with the caller region and what fixed it, and the slots fixed to two different regions.
#[derive(Default)]
pub(super) struct RegionInst {
    slots: BTreeMap<String, (String, String)>,
    failed: BTreeSet<String>,
}

impl RegionInst {
    /// Fixes `slot` to `r`, which `what` names, if `admits` and nothing fixed it yet. A slot
    /// fixed to another region fails: returns that region and what fixed it.
    pub(super) fn fix(
        &mut self,
        slot: &str,
        r: &str,
        what: &dyn Fn() -> String,
        admits: bool,
    ) -> Option<(&str, &str)> {
        if !self.slots.contains_key(slot) {
            if admits {
                self.slots.insert(slot.to_string(), (r.to_string(), what()));
            }
            return None;
        }
        let (a, w) = &self.slots[slot];
        if a == r {
            return None;
        }
        self.failed.insert(slot.to_string());
        Some((a, w))
    }

    /// The caller region slot `r` is fixed to.
    pub(super) fn get(&self, r: &str) -> Option<&str> {
        self.slots.get(r).map(|(a, _)| a.as_str())
    }

    /// Region `r` instantiated, kept where nothing fixed it.
    pub(super) fn renamed(&self) -> impl Fn(&str) -> String + '_ {
        |r| self.get(r).unwrap_or(r).to_string()
    }

    /// `renamed` for a handler's signature, where `caller` reads as `_` (`CallSlots::Signature`).
    pub(super) fn sig_renamed(&self) -> impl Fn(&str) -> String + '_ {
        |r| {
            let s = CallSlots::Signature.slot(r);
            self.get(s).unwrap_or(s).to_string()
        }
    }

    /// Whether `t` names no failed slot: after a mismatch, its instantiated type says nothing.
    pub(super) fn unfailed(&self, t: &Ty) -> bool {
        let mut regions = Vec::new();
        t.regions(&mut regions);
        !regions.iter().any(|r| self.failed.contains(r))
    }

    /// Each fixed slot with its caller region.
    pub(super) fn into_regions(self) -> BTreeMap<String, String> {
        (self.slots.into_iter()).map(|(s, (r, _))| (s, r)).collect()
    }

    /// Each fixed slot with its caller region, as `region_pairs` lists them.
    pub(super) fn pairs(&self) -> Vec<(String, String)> {
        (self.slots.iter())
            .map(|(s, (r, _))| (s.clone(), r.clone()))
            .collect()
    }
}

/// Whose region slots a call or `with` fixes (R-Home), which decides how a slot reads.
#[derive(Clone, Copy)]
pub(super) enum CallSlots {
    /// A function's signature or a handler's (its capability parameters and fields), where
    /// `caller` is the caller's ambient region, as `_` is. Its call fixes slots only once its
    /// capabilities matched their parameters.
    Signature,
    /// A callback's type; its capabilities' effect instances fix slots only if they matched
    /// their parameters (`caps_ok`).
    Callback { caps_ok: bool },
}

impl CallSlots {
    pub(super) fn slot(self, s: &str) -> &str {
        match self {
            CallSlots::Signature if s == CALLER => AMBIENT,
            CallSlots::Signature | CallSlots::Callback { .. } => s,
        }
    }
}

/// Each region position of `param` with the region `arg` has there, as (callee region, caller
/// region) pairs (R-Home clause 4): the two types walked together, every constructor's regions
/// and type arguments, so no position is left out. A `fn` or `dyn` type's capability whose
/// effect carries a region (`cx.0`) serves the region it names, its unwritten one the `_` of
/// the unit that wrote the type: the callee's `_` slot, the caller's ambient region `cx.1`.
pub(super) fn region_pairs(param: &Ty, arg: &Ty, cx: PairCx<'_>, out: &mut Vec<(String, String)>) {
    let pair = |p: &Ty, a: &Ty, out: &mut Vec<(String, String)>| region_pairs(p, a, cx, out);
    match (param, arg) {
        (Ty::Boxed(p, t), Ty::Boxed(a, u))
        | (Ty::RRef(p, t), Ty::RRef(a, u))
        | (Ty::Gen(p, t), Ty::Gen(a, u))
        | (Ty::Ptr(p, t), Ty::Ptr(a, u))
        | (Ty::Rc(_, p, t), Ty::Rc(_, a, u)) => {
            out.push((p.clone(), a.clone()));
            pair(t, u, out);
        }
        (Ty::Mem(p), Ty::Mem(a)) => out.push((p.clone(), a.clone())),
        (Ty::Named(n, p, pa), Ty::Named(m, a, aa)) if n == m => {
            if let (Some(p), Some(a)) = (p, a) {
                out.push((p.to_string(), a.to_string()));
            }
            for (pt, at) in pa.iter().zip(aa) {
                pair(pt, at, out);
            }
        }
        (Ty::Borrow(_, t, _), Ty::Borrow(_, u, _))
        | (Ty::Atomic(t), Ty::Atomic(u))
        | (Ty::Mutex(t), Ty::Mutex(u))
        | (Ty::Cont(t, _), Ty::Cont(u, _))
        | (Ty::Queue(t, _), Ty::Queue(u, _))
        | (Ty::Slots(t, _), Ty::Slots(u, _))
        | (Ty::Slice(t), Ty::Slice(u))
        | (Ty::Array(_, t), Ty::Array(_, u)) => pair(t, u, out),
        // An owner's written brand is a region position like any other, paired with the brand of
        // the owner passed (clause 6: `o: Pool[r; N]` given `p` fixes `r` to `p`); the types it
        // lists are positions too.
        (Ty::Owner(_, p, ps), Ty::Owner(_, a, qs)) => {
            if let (Some(p), Some(a)) = (p, a) {
                out.push((p.clone(), a.clone()));
            }
            for (p, q) in ps.iter().zip(qs) {
                pair(p, q, out);
            }
        }
        (Ty::Fn(f), Ty::Fn(g)) => fn_region_pairs(f, g, cx, out),
        (Ty::Dyn(p, _, _, f), Ty::Dyn(a, _, _, g)) => {
            out.push((p.clone(), a.clone()));
            fn_region_pairs(f, g, cx, out);
        }
        // No region position, or the two types differ there (W-Type judges them).
        (
            scalar_ty!()
            | Ty::Named(..)
            | Ty::Boxed(..)
            | Ty::Borrow(..)
            | Ty::RRef(..)
            | Ty::Ptr(..)
            | Ty::Mem(_)
            | Ty::Slice(..)
            | Ty::Gen(..)
            | Ty::Rc(..)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_)
            | Ty::Mutex(_)
            | Ty::Slots(..)
            | Ty::Array(..)
            | Ty::Owner(..)
            | Ty::Fn(_)
            | Ty::Dyn(..)
            | Ty::Param(_),
            _,
        ) => {}
    }
}

/// Whether a parameter of declared type `t` is a callback the code receiving it may run only on
/// its own thread: not `portable` (R-Spawn clause 7) nor `held`. What its captures read never
/// runs beside that code's writes, since a child it starts writes no storage it shares (clause
/// 14), so they are not handed on for R-Spawn clause 15, but for what the capabilities that code
/// gives it write inside it (clause 26, `CallbackSummary::given_puts`).
fn quiet_callback(t: &Ty, held: bool) -> bool {
    matches!(t, Ty::Fn(cb) if !cb.portable && !held)
}

/// The values a use hands on, as `Checker::owners_handed` reads them: each one's type and
/// origins, and what a message calls it.
type HandedValues<'a> = (&'a [Ty], &'a [BTreeSet<usize>], &'a dyn Fn(usize) -> String);

/// `Checker::unnamed_reach`'s reading of a position: the storage one of its type's storage is
/// at the call, and what a position (parameter index, its type) hides.
type PositionTests<'a> = (
    &'a dyn Fn(&Storage) -> BTreeSet<Storage>,
    &'a dyn Fn(usize, &Ty) -> Hides,
);

/// Whether a place of type `v` may be the referent of a borrow whose pointee is `u`: one
/// constructor, recursively, regions and mutability aside; a type parameter, an erroneous or
/// opaque type either side may be anything, as may a vector. An atomic cell may hold
/// its integer; a name no struct or enum declares is a type parameter `fill_homes`
/// has not marked (`Instance::field`).
pub(super) fn may_be(u: &Ty, v: &Ty, declared: &dyn Fn(&str) -> bool) -> bool {
    let all = |a: &[Ty], b: &[Ty]| {
        a.len() == b.len() && a.iter().zip(b).all(|(a, b)| may_be(a, b, declared))
    };
    match (u, v) {
        (Ty::Param(_) | Ty::Error | Ty::Answer(_), _)
        | (_, Ty::Param(_) | Ty::Error | Ty::Answer(_))
        | (Ty::Simd(..) | Ty::Mask(..), _)
        | (_, Ty::Simd(..) | Ty::Mask(..)) => true,
        (Ty::Atomic(a), b) | (b, Ty::Atomic(a)) if may_be(a, b, declared) => true,
        (Ty::Named(n, ..), _) if !declared(n) => true,
        (_, Ty::Named(n, ..)) if !declared(n) => true,
        (Ty::Named(n, _, a), Ty::Named(m, _, b)) => n == m && all(a, b),
        (Ty::Borrow(_, a, _), Ty::Borrow(_, b, _))
        | (Ty::Boxed(_, a), Ty::Boxed(_, b))
        | (Ty::RRef(_, a), Ty::RRef(_, b))
        | (Ty::Ptr(_, a), Ty::Ptr(_, b))
        | (Ty::Slice(a), Ty::Array(_, b) | Ty::Slice(b))
        | (Ty::Array(_, a), Ty::Slice(b))
        | (Ty::Gen(_, a), Ty::Gen(_, b))
        | (Ty::Rc(_, _, a), Ty::Rc(_, _, b))
        | (Ty::Array(_, a), Ty::Array(_, b))
        | (Ty::Mutex(a), Ty::Mutex(b))
        | (Ty::Atomic(a), Ty::Atomic(b)) => may_be(a, b, declared),
        _ => std::mem::discriminant(u) == std::mem::discriminant(v),
    }
}

/// What a position of a parameter's type hides of what its argument reaches (R-Spawn clause
/// 15), ordered by how much of the argument's reach counts.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Hides {
    /// Nothing: its type shows every reference it may hold.
    Nothing,
    /// A value of an unbounded type parameter of the calling code: the region storage the
    /// argument reaches, but not the storage behind the caller's own type parameters' values,
    /// which the caller's caller judges where it instantiates them.
    Regions,
    /// A reference its type does not show: everything the argument reaches.
    All,
}

/// `t` with each home of a homed type in it where a literal reads its expected type (`t` itself,
/// a type argument, a box's or an array's contents) replaced by `home` of it, and every other
/// region by `other` of it (a `fn` or `dyn` type's own binders kept, `Ty::map_regions`).
fn inst_values(t: &Ty, home: &dyn Fn(&str) -> String, other: &dyn Fn(&str) -> String) -> Ty {
    let inner = |u: &Ty| Box::new(inst_values(u, home, other));
    match t {
        Ty::Named(n, h, args) => {
            let args = args.iter().map(|a| inst_values(a, home, other)).collect();
            Ty::Named(n.clone(), h.as_deref().map(home).map(TyName::from), args)
        }
        Ty::Boxed(r, u) => Ty::Boxed(other(r), inner(u)),
        Ty::Array(n, u) => Ty::Array(n.clone(), inner(u)),
        scalar_ty!()
        | Ty::Borrow(..)
        | Ty::RRef(..)
        | Ty::Ptr(..)
        | Ty::Mem(_)
        | Ty::Slice(..)
        | Ty::Gen(..)
        | Ty::Rc(..)
        | Ty::Cont(..)
        | Ty::Queue(..)
        | Ty::Atomic(_)
        | Ty::Mutex(_)
        | Ty::Slots(..)
        | Ty::Owner(..)
        | Ty::Fn(_)
        | Ty::Dyn(..)
        | Ty::Param(_) => t.map_regions(other),
    }
}

/// What `region_pairs` reads besides the types: whether an effect carries a region, and the
/// caller's ambient region.
pub(super) type PairCx<'a> = (&'a dyn Fn(&str) -> bool, &'a str);

/// `region_pairs` of two `fn` types: their parameters and results, and each capability's
/// region where its effect carries one (filled: an unwritten one is `_`, the writer's, R-Home
/// clause 5; the caller's `_` is its ambient region `cx.1`), and its effect arguments' regions.
/// The type's own `for<…>` binders are no slot of the code it is handed to.
fn fn_region_pairs(f: &FnTy, g: &FnTy, cx: PairCx<'_>, out: &mut Vec<(String, String)>) {
    let mut inner = Vec::new();
    for (p, q) in f.params.iter().zip(&g.params) {
        region_pairs(p, q, cx, &mut inner);
    }
    region_pairs(&f.ret, &g.ret, cx, &mut inner);
    for (p, q) in f.caps.iter().zip(&g.caps) {
        if cx.0(&p.effect)
            && let (Some(callee), Some(caller)) = (&p.region, &q.region)
        {
            let caller = if caller == AMBIENT { cx.1 } else { caller };
            inner.push((callee.clone(), caller.to_string()));
        }
        for ((x, _), (y, _)) in p.effect_args.iter().zip(&q.effect_args) {
            region_pairs(x, y, cx, &mut inner);
        }
    }
    out.extend(inner.into_iter().filter(|(p, _)| !f.rparams.contains(p)));
}

/// R-Home: the regions of the effect instance capability parameter `p` names, each paired with
/// the region of `c`'s there, as `region_pairs` pairs a value argument's.
fn cap_region_pairs(p: &CapParam, c: &CapInfo, cx: PairCx<'_>) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for ((x, _), y) in p.effect_args.iter().zip(&c.sig.args) {
        region_pairs(x, y, cx, &mut out);
    }
    out
}

/// R-Owner: the parameter whose owner a result borrowing an unbranded owner (`-> &mut Pool`)
/// lends: the one parameter borrowing an owner among those the result's origins name (every
/// parameter when it declares none). The result takes that parameter's brand, in the body and
/// at each call; with no such parameter or several it stays unbranded.
pub(super) fn lent_owner(params: &[Param], ret: &Ty) -> Option<usize> {
    let Ty::Borrow(_, t, origins) = ret else {
        return None;
    };
    if !matches!(**t, Ty::Owner(_, None, _)) {
        return None;
    }
    let named = |p: &Param| {
        (origins.as_ref()).is_none_or(|d| d.iter().any(|o| o.path.first() == Some(&p.name)))
    };
    let mut lending = (params.iter().enumerate())
        .filter(|(_, p)| matches!(p.ty, Ty::Borrow(..)) && binds_region(&p.ty) && named(p))
        .map(|(i, _)| i);
    let i = lending.next()?;
    lending.next().is_none().then_some(i)
}

/// R-Owner: an unbranded owner written in a type argument where a brand may stand (its top, or
/// behind a borrow) is a brand hole, which the call fills as it fixes its `_` regions: from the
/// brand the argument's type has there (`keep<Pool>(&mut c.nodes, 0)` instantiates
/// `T = Pool[q;]`, `id<&mut Pool>(&mut q)` instantiates `T = &mut Pool[q;]`). One no argument
/// fills stays unbranded: an unbranded `&mut Pool` points only at storage no binder names. A
/// by-value argument fills no hole at its parameter's top: an owner moved into a type parameter
/// is no binder's.
fn fill_brand_holes(mut sub: Vec<(String, Ty)>, params: &[Param], tys: &[Ty]) -> Vec<(String, Ty)> {
    if !sub.iter().any(|(_, t)| brand_hole(t, true)) {
        return sub;
    }
    let mut found = Vec::new();
    for (p, t) in params.iter().zip(tys) {
        params_at(&p.ty, t, false, &mut found);
    }
    for (n, t) in &mut sub {
        for (_, arg, behind) in found.iter().filter(|(m, ..)| m == n) {
            *t = filled(t, arg, *behind);
        }
    }
    sub
}

/// Whether `t` has an unbranded owner where a brand may stand: its top (`own`) or behind a
/// borrow or `Ptr`.
fn brand_hole(t: &Ty, own: bool) -> bool {
    match t {
        Ty::Owner(_, r, _) => own && r.is_none(),
        _ => {
            let behind = matches!(t, Ty::Borrow(..) | Ty::Ptr(..));
            t.args().any(|(_, a)| brand_hole(a, behind))
        }
    }
}

/// `t` with each brand hole (`brand_hole`) filled from the brand `arg` has there.
fn filled(t: &Ty, arg: &Ty, own: bool) -> Ty {
    match (t, arg) {
        (Ty::Owner(_, None, _), Ty::Owner(_, Some(r), _)) if own => t.branded(r),
        _ if t.same_head(arg) && !matches!(t, Ty::Owner(..)) => {
            let behind = matches!(t, Ty::Borrow(..) | Ty::Ptr(..));
            let args = (t.args().zip(arg.args())).map(|((_, x), (_, y))| filled(x, y, behind));
            t.with_args(args.collect::<Vec<_>>())
        }
        _ => t.clone(),
    }
}

/// Each type parameter of `param` with the part of `arg` it stands for, and whether it stands
/// behind a borrow or `Ptr` (`behind`).
fn params_at<'a>(param: &Ty, arg: &'a Ty, behind: bool, out: &mut Vec<(String, &'a Ty, bool)>) {
    match param {
        Ty::Param(n) => out.push((n.clone(), arg, behind)),
        _ if param.same_head(arg) => {
            let behind = matches!(param, Ty::Borrow(..) | Ty::Ptr(..));
            for ((_, p), (_, a)) in param.args().zip(arg.args()) {
                params_at(p, a, behind, out);
            }
        }
        _ => {}
    }
}

/// The atom a capability supplied for parameter `p` is charged as in its callee, which performs
/// on it as `p`'s effect (R-Residual clause 1), at the supplied instance's arguments.
fn param_atom(p: &CapParam, c: &CapInfo) -> Atom {
    Atom::Named(EffAtom::instance(&p.effect, &c.sig.args))
}

/// The arguments a declared result origin `&{v…} T` names: per origin path, the index of the
/// parameter `v` among `params`, the argument passed for it and what that borrows.
fn declared_args<'a>(
    declared: &'a [OriginPath],
    params: &'a [Param],
    args: &'a [Expr],
    per_arg: &'a [BTreeSet<usize>],
) -> impl Iterator<Item = (&'a OriginPath, usize, &'a Expr, &'a BTreeSet<usize>)> {
    declared.iter().filter_map(|path| {
        let root = path.path.first()?;
        let i = params.iter().position(|p| p.name == *root)?;
        Some((path, i, args.get(i)?, per_arg.get(i)?))
    })
}

impl<'p> Checker<'p> {
    fn region_cap(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        owner: &str,
        which: RegionCap,
        span: Span,
    ) -> Option<CapInfo> {
        let owner_id = match ctx.lookup(owner) {
            Some(Binding::Local(id)) if matches!(ctx.locals[*id].ty(), Ty::Owner(..)) => *id,
            _ => {
                let msg = format!("`{owner}` is not a region owner in scope");
                self.err(Rule::Name, span, msg);
                return None;
            }
        };
        let region = self.live_owner(ctx, flow, owner, span)?;
        if which == RegionCap::Alloc && !ctx.active.contains(&region) {
            let msg = format!("`{owner}.alloc` is ambient only inside `with {owner} {{ … }}`");
            self.err(Rule::Owner, span, msg);
            return None;
        }
        let role = match which {
            RegionCap::Alloc => Role::Alloc,
            RegionCap::Free => Role::Free,
        };
        // Its allocations and release run its backings' clauses (R-Owner clause 5), which need
        // what the owner depends on (R-Escape).
        self.check_deps(ctx, flow, owner_id, span);
        let origins = flow.origins(owner_id);
        // Entering it runs its backings' clauses: handed on, it writes what they write.
        let puts = ctx.use_backing_puts(flow, origins, role);
        let mut info = self.owner_cap(role, region, puts);
        info.node = Some(owner_id);
        // Its allocations through a backing out of view charge `Alloc` where the token is used
        // (`op_eff`, `call_eff`: an owner's token's `use_row`; R-Owner clause 7); its `free` runs
        // none.
        let carried = self.carried(ctx, flow, origins);
        if role == Role::Alloc
            && let Some(a) = self.owner_charge(&carried, (role, None))
        {
            Rc::make_mut(&mut info.sig).row.insert(a.clone());
            Rc::make_mut(&mut info.use_row).insert(a);
        }
        // Its `alloc` refills through the backings in view: its clause row is closed over each
        // one's atom and clause row, as a handler instance's over its Δ_inst's (R-BoundSupply
        // clause 7), so code it is supplied to is held to them; their rows were charged where
        // the owner was made, not at each use (R-Owner clause 7). So it may diverge by its
        // backings' causes, as such an instance does by its Δ_inst's (`sig_why`): a backing that
        // is a capability parameter is inferred `terminates` where the token's use must not
        // diverge, as its own use would be (R-Conform clause 6, R-Bound).
        if role == Role::Alloc {
            let mut why = SigWhy::default();
            for b in &carried.known {
                let row = &mut Rc::make_mut(&mut info.sig).row;
                row.insert(b.sig.atom());
                row.extend(b.sig.row.iter().cloned());
                if b.sig.may_diverge() {
                    why.diverge
                        .extend(b.cause(Narrowing::Attr(BoundAttr::Terminates)));
                }
            }
            if !why.diverge.is_empty() {
                info.why = Some(Rc::new(why));
            }
        }
        let (backs, reach) = ctx.backing_reach(flow, origins, &carried.known);
        if !backs.is_empty() {
            // Entering it enters its backings' instances and Δ_inst: more than one where the
            // owner is a join of owners over different backings.
            let mut loan_reach: BTreeMap<usize, Fact> = BTreeMap::new();
            for b in &carried.known {
                for (&z, f) in b.loan_reach.iter() {
                    loan_reach.entry(z).or_default().extend(f.iter().cloned());
                }
            }
            info.backs = Rc::new(reach.keys().copied().collect());
            info.reach = Rc::new(reach);
            info.loan_reach = Rc::new(loan_reach);
        }
        // Its allocations run the backing of each owner it may be that this code was handed,
        // which this code cannot see (`Carried::unseen`, as `backing_entry`); its `free` runs
        // none. An owner made here over a handed one (`arena[x.alloc]()`) runs that backing for
        // the code here, so this point enters a backing (control conformance). Met here, it is a
        // stand-in among the backings the capability carries to code it is handed to, or to an
        // instance given it in its Δ_inst.
        if role == Role::Alloc && carried.unseen.is_some() {
            if let Some(at) = self.at {
                self.visit(Edge::Backing { at: Point::At(at) });
            }
            let reached = flow.reach(origins);
            self.unseen_backing(ctx, flow, (&reached, NO_ARGS), span);
            let s = self.stand_in(ctx, reached, true);
            Rc::make_mut(&mut info.backs).insert(s);
        }
        Some(info)
    }

    /// `r.alloc` or `r.free` (by `role`) of the owner of `region`, which enters clauses writing
    /// `puts` (its backings'). Region owners are local handlers with empty clause rows (design
    /// §4.2) whose state is the owner's allocator: a token whose use writes that state
    /// (`owner_state_write`) writes its state plainly, so it, and every instance whose Δ_inst
    /// it is, stays on one thread (R-ShareCap clause 1, R-SharedState).
    pub(super) fn owner_cap(
        &mut self,
        role: Role,
        region: String,
        puts: BTreeSet<Storage>,
    ) -> CapInfo {
        let op = if role == Role::Alloc { "alloc" } else { "free" };
        let mut sig = self.effect_sig(role.effect(), Vec::new());
        sig.kinds.insert(op.into(), Kind::Tail);
        sig.attrs.recv = Recv::Shared;
        sig.writes_state = role.owner_state_write(&region).is_some();
        sig.region = Some(region);
        let mut info = CapInfo::new(sig, OPAQUE, self.uid());
        info.puts = Rc::new(puts);
        info
    }

    /// The capability `x` names; reported at `span` otherwise.
    fn lookup_cap<'c>(&mut self, ctx: &'c Ctx, x: &str, span: Span) -> Option<&'c CapInfo> {
        let (rule, msg) = match ctx.lookup(x) {
            Some(Binding::Cap(c)) => {
                self.supplied.insert(c.uid);
                return Some(c);
            }
            Some(_) => (Rule::Cap, format!("`{x}` is a value, not a capability")),
            None => (Rule::Name, format!("capability `{x}` is not in scope")),
        };
        self.err(rule, span, msg);
        None
    }

    /// The capabilities a `[…]` list names; errors point at the argument.
    pub(super) fn resolve_caps(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        names: &[CapArg],
    ) -> Option<Vec<CapInfo>> {
        let mut out = Vec::new();
        for n in names {
            out.push(match &n.kind {
                CapArgKind::Region(o, which) => self.region_cap(ctx, flow, o, *which, n.span)?,
                CapArgKind::Name(x) => self.lookup_cap(ctx, x, n.span)?.clone(),
            });
        }
        Some(out)
    }

    /// W-Cap: each capability of `got` handles the effect instance its parameter names, `sub`
    /// substituted, up to the regions the caller then pairs (`cap_region_pairs`) and checks
    /// (`cap_instance_check`).
    pub(super) fn match_cap_params_subst(
        &mut self,
        params: &[CapParam],
        sub: &[(String, Ty)],
        got: &[CapInfo],
        span: Span,
        what: &str,
    ) -> bool {
        if params.len() != got.len() {
            let msg = format!(
                "{what} takes {} capabilities, {} given",
                params.len(),
                got.len()
            );
            self.err(Rule::Arity, span, msg);
            return false;
        }
        for (p, c) in params.iter().zip(got) {
            let exp = self.cap_param_args(p, sub);
            if !c.sig.instance_of(&self.idx, &p.effect, &exp) {
                // A parameter naming an effect short of its type arguments was reported where
                // it is declared (W-TypeArity; R-Canon for a trait op's row atom): no
                // capability can match it, and saying so again here names nothing to fix.
                let arity = (self.idx.effect_decl(p.effect.as_str()))
                    .map_or(0, |e| TypeParam::types(&e.tparams).count());
                if exp.len() >= arity {
                    self.cap_mismatch(p, &exp, c, span, what);
                }
                return false;
            }
        }
        true
    }

    /// The region `_` is of code with type parameters `tparams`, instantiated at `targs`, that
    /// is given no capability serving it: it installs no canonical handler that allocates there
    /// (R-Canon clause 8), so its `canon` bounds hold where they hold in any one region. That is
    /// a region its arguments name, where this code's `_` (`None`) meets a bound in none.
    fn unsupplied_region(
        &self,
        ctx: &Ctx,
        tparams: &[TypeParam],
        targs: &[(Ty, Span)],
    ) -> Option<String> {
        if TypeParam::types(tparams).all(|tp| tp.bound.canon.is_empty()) {
            return None;
        }
        let args: Vec<Ty> = (targs.iter())
            .map(|(t, _)| self.resolve_regions(ctx, t))
            .collect();
        let sub = subst_for(tparams, &args);
        let holds = |served: &str| {
            (TypeParam::types(tparams).zip(&args)).all(|(tp, t)| {
                !(self.bound_misses(tp, t, &sub, None, served).iter())
                    .any(|m| m.rule() == Rule::Canon)
            })
        };
        let named = std::cell::RefCell::new(BTreeSet::new());
        for t in &args {
            t.map_regions(&|r| {
                named.borrow_mut().insert(r.to_string());
                r.to_string()
            });
        }
        let mut named = named.into_inner();
        named.remove(self.ambient_reg());
        if named.is_empty() || holds(AMBIENT) {
            return None;
        }
        named.into_iter().find(|r| holds(r))
    }

    /// The instantiation a call or `with` (`what`) makes of code with type parameters `tparams`
    /// and capability parameters `params`, given `got`: the type arguments checked (against
    /// what it destroys of them, `bound`), the capabilities matched at their substitution
    /// (W-Cap), and what destroying the type parameters in `destroys` runs here. A closure call
    /// takes no type arguments and drop glue finds its capabilities by the value's regions
    /// (`glue_cap`), so neither instantiates here.
    pub(super) fn instantiate(
        &mut self,
        ctx: &mut Ctx,
        what: &str,
        (tparams, targs): (&[TypeParam], &[(Ty, Span)]),
        (params, got): (&[CapParam], &[CapInfo]),
        (bound, destroys): (&BTreeSet<String>, &BTreeSet<String>),
        span: Span,
    ) -> Inst {
        let supplied: Vec<(&str, &CapInfo)> =
            (params.iter().map(|p| p.name.as_str())).zip(got).collect();
        // The callee's `_` is here the region a capability supplied for one serving it serves,
        // the root's being this code's `_` (R-Canon clause 8).
        let serving = match (params.iter().zip(got)).find(|(p, _)| {
            self.idx.carries_region(&p.effect) && p.region.as_deref().is_none_or(|r| r == AMBIENT)
        }) {
            Some((_, g)) => g.sig.region.clone(),
            None => self.unsupplied_region(ctx, tparams, targs),
        }
        .unwrap_or_else(|| self.ambient_reg().to_string());
        let served = Some(serving.as_str())
            .filter(|r| *r != self.ambient_reg())
            .unwrap_or(AMBIENT);
        let bound = Some((&supplied[..], Some(bound), served));
        let ts = self.check_type_args(ctx, what, tparams, targs, bound, span);
        let sub = (ts.as_ref()).map_or_else(Vec::new, |ts| subst_for(tparams, ts));
        let ok = self.match_cap_params_subst(params, &sub, got, span, what) && ts.is_some();
        // What the callee installs at its bounded parameters, it installs at these instances
        // with capabilities serving its `_`, here `serving` (R-Canon clause 11); a bound that
        // does not resolve was reported, and installs nothing.
        if let Some(ts) = &ts {
            let held: Vec<Ty> = (TypeParam::types(tparams).zip(ts))
                .map(|(tp, t)| {
                    let bounded = !tp.bound.canon.is_empty() || tp.bound.reflect.is_some();
                    match bounded && !self.bound_misses(tp, t, &sub, None, served).is_empty() {
                        true => Ty::Error,
                        false => self.resolve_regions(ctx, t),
                    }
                })
                .collect();
            let uses = self.canon_uses(self.bound_installs(tparams, &held, &serving), &serving);
            self.canon_use_pools(Some(ctx), (&uses, &[]), &serving, span);
        }
        let reach = (ts.as_ref()).map_or_else(Reach::default, |ts| {
            self.destroyed_instances(ctx, (tparams, ts), destroys)
        });
        (ts, sub, reach, ok)
    }

    fn cap_mismatch(&mut self, p: &CapParam, exp: &[Ty], c: &CapInfo, span: Span, what: &str) {
        let (n, e, g) = (&p.name, fmt_effect(&p.effect, exp), c.sig.key());
        let msg = format!("{what}: `{n}` expects `{e}`, given a `{g}` capability");
        self.err(Rule::Cap, span, msg);
    }

    /// W-Cap once R-Home has fixed the call's regions (`inst`, read through `rename`): each
    /// capability of `got` handles exactly the instance its parameter names, as an argument has
    /// its parameter's instantiated type; one naming a slot fixed twice says nothing.
    pub(super) fn cap_instance_check(
        &mut self,
        (params, got): (&[CapParam], &[CapInfo]),
        sub: &[(String, Ty)],
        (inst, rename): (&RegionInst, impl Fn(&str) -> String),
        span: Span,
        what: &str,
    ) {
        for (p, c) in params.iter().zip(got) {
            if p.effect_args.iter().all(|(t, _)| inst.unfailed(t)) {
                let args = (p.effect_args.iter())
                    .map(|(t, _)| t.map_regions(&rename).subst_ty(sub))
                    .collect();
                let exp = self.effect_args(&p.effect, args);
                if exp != c.sig.args {
                    self.cap_mismatch(p, &exp, c, span, what);
                }
            }
        }
    }

    /// Checks a built-in's arguments in order. With `ArgTypes::Deferred` the caller checks their
    /// types itself, after it has fixed the ambient region of the call (R-Home).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_args(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        params: &[Ty],
        types: ArgTypes,
        args: &[Expr],
        span: Span,
        what: &str,
        held: &[usize],
    ) -> Args {
        let footed = (params, &[][..], &[][..]);
        let of = Seed {
            lockless: true,
            ..Seed::NONE
        };
        let seed = (types, of);
        let mut out = self.check_args_footed(ctx, flow, footed, seed, args, span, what, held);
        // It stores through an `&mut` operand alone, never through a value it is handed, whose
        // type parameter it knows no more of than this code (`replace(&mut *x, v)`, `v: T`).
        for (h, t) in out.holders.iter_mut().zip(&out.tys) {
            if !matches!(t, Ty::Borrow(Mutability::Mut, ..)) {
                h.clear();
            }
        }
        // Nor in one part of what an operand brings a borrow of another.
        out.gains = (0..args.len())
            .map(|i| (i, (0..args.len()).filter(|&j| j != i).collect()))
            .collect();
        self.cross_args(ctx, flow, &out, &[], span);
        out
    }

    /// R-Store across a call supplied the capabilities `caps`: what it is handed may be stored
    /// at any holder position of its arguments and capabilities (`write_back_owned`), read
    /// through the borrows it is given as they are here (R-Escape clause 1), together with the
    /// owners of the regions each argument's type lives in (`region_owners`), of which storage
    /// keeps what a value of its type keeps (`keep_origins`): a `T` may hold the value under a
    /// type naming none of its regions, so it depends on their owners; a `Buf` of integers in
    /// `pool` names where its storage lies, and its type carries the dependency.
    pub(super) fn cross_args(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        out: &Args,
        caps: &[CapInfo],
        span: Span,
    ) {
        // A `fn` value is never stored (W-FnValue clause 3), and its code stores no borrow
        // where it is handed on (W-ClosureBorrow clause 5): what it reaches lands nowhere.
        let (reached, owners): (Vec<BTreeSet<usize>>, Vec<BTreeSet<usize>>) =
            (out.origins.iter().zip(&out.tys).zip(&out.kept))
                .map(|((o, t), kept)| match t {
                    Ty::Fn(..) => Default::default(),
                    _ => {
                        let mut reached = ctx.reach_handed(flow, o);
                        reached.extend(*kept);
                        (reached, self.region_owners(ctx, flow, t))
                    }
                })
                .unzip();
        let parts = (
            &out.tys[..],
            &out.holders[..],
            &out.origins[..],
            &out.lent[..],
        );
        let handed = (&reached[..], &BTreeSet::new());
        let landing = (caps, out.locks, &out.gains);
        self.write_back_owned(ctx, flow, parts, handed, &owners, landing, span);
    }

    /// What a value of type `ty` depends on through the regions its type names (R-Escape clause
    /// 5), wherever it goes: the binder of each, or, of a region the value itself owns, only
    /// what the binder depends on, its owner's backing and what stores into the region gained.
    pub(super) fn region_owners(&self, ctx: &Ctx, flow: &Flow, ty: &Ty) -> BTreeSet<usize> {
        let (mut rs, mut out) = (Vec::new(), BTreeSet::new());
        ty.held_regions(&mut rs);
        for r in &rs {
            let owned = self.idx.owns_region(ty, r);
            out.extend(ctx.region_binder(r).filter(|_| !owned));
            ctx.region_gains(flow, r, &mut out);
        }
        out
    }

    /// What the homes a value of type `ty` owns came to depend on (`region_owners`): what an
    /// exit judges of it beside its origins.
    pub(super) fn home_gains(&self, ctx: &Ctx, flow: &Flow, ty: &Ty) -> BTreeSet<usize> {
        let (mut rs, mut out) = (Vec::new(), BTreeSet::new());
        if !self.idx.owns_homes() {
            return out;
        }
        ty.held_regions(&mut rs);
        for r in &rs {
            if self.idx.owns_region(ty, r) {
                ctx.region_gains(flow, r, &mut out);
            }
        }
        out
    }

    /// The type an argument is expected at when `p`, its parameter's type, is in the callee's
    /// own terms (`ArgTypes::Deferred`): each home of a homed type in it, at any depth a literal
    /// reads it from (`inst_values`), and each other region it names, read through what fixes
    /// it first, the capabilities (`seed.pairs`), an earlier argument (`before`, parameter types
    /// with argument types) or the call's expected result type (`seed.wanted`). Where nothing
    /// does, a home, `_` and a region parameter (`seed.rparams`) are the caller's ambient region,
    /// which a literal there took before and which the call fixes where nothing later does:
    /// never a callee region's name (R-Home clauses 4, 8, 10). Outside a signature (a closure's
    /// or callback's call) the types are the caller's already, `_` the unit's ambient region:
    /// each is expected as it is written.
    fn deferred_expected<'t>(
        &self,
        p: &'t Ty,
        seed: Seed<'_>,
        before: (&[Ty], &[Ty]),
    ) -> Cow<'t, Ty> {
        if !seed.signature {
            return Cow::Borrowed(p);
        }
        let mut rs = Vec::new();
        p.regions(&mut rs);
        if rs.is_empty() {
            return Cow::Borrowed(p);
        }
        // The first that fixes a slot holds: the capabilities, then the arguments, as at
        // `fix_call_slots`, then the call's expected result type.
        let amb = self.ambient_reg();
        let mut pairs = seed.pairs.to_vec();
        for (pt, t) in before.0.iter().zip(before.1) {
            region_pairs(pt, t, (&|e| self.idx.carries_region(e), amb), &mut pairs);
        }
        pairs.extend_from_slice(seed.wanted);
        let fixed = |s: &str| {
            let slot = CallSlots::Signature.slot(s);
            (pairs.iter())
                .find(|(x, _)| CallSlots::Signature.slot(x) == slot)
                .map(|(_, r)| r.clone())
        };
        let home = |h: &str| match h {
            prelude::HEAP => h.to_string(),
            _ => fixed(h).unwrap_or_else(|| amb.to_string()),
        };
        // An unfixed `_` and region parameter are the caller's ambient region; `heap` and an
        // owner parameter's region keep their names.
        let slot = |r: &str| {
            CallSlots::Signature.slot(r) == AMBIENT || seed.rparams.iter().any(|p| p == r)
        };
        let other = |r: &str| match fixed(r) {
            Some(x) => x,
            None if slot(r) => amb.to_string(),
            None => r.to_string(),
        };
        Cow::Owned(inst_values(p, &home, &other))
    }

    /// Each callee region slot capability parameters `caps` fix, given `got`, with the region
    /// they fix it to, as `fix_call_slots` reads them: the region one serves, then the regions
    /// of its effect instance.
    fn cap_slot_pairs(&self, caps: &[CapParam], got: &[CapInfo]) -> Vec<(String, String)> {
        let carries = |e: &str| self.idx.carries_region(e);
        let mut out = Vec::new();
        for (p, c) in caps.iter().zip(got) {
            if let Some(r) = &c.sig.region {
                out.push((
                    p.region.as_deref().unwrap_or(AMBIENT).to_string(),
                    r.clone(),
                ));
            }
            out.extend(cap_region_pairs(p, c, (&carries, self.ambient_reg())));
        }
        out
    }

    /// `check_args` for a callee whose footprints (R-Footprint) are `foots`, one per parameter;
    /// a parameter without one may write everything through its argument. `keeps[i]`: the
    /// callee changes no shape behind its `&mut` parameter `i` (R-Footprint clause 4). With
    /// `ArgTypes::Deferred`, `seed` holds the callee's region slots its capabilities fixed with
    /// the regions they fixed them to, and its region parameters (`deferred_expected`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_args_footed(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (params, foots, keeps): Footed<'_>,
        (types, seed): (ArgTypes, Seed<'_>),
        args: &[Expr],
        span: Span,
        what: &str,
        held: &[usize],
    ) -> Args {
        let mut out = Args::default();
        if params.len() != args.len() {
            let count = |n: usize| match n {
                1 => "1 argument".to_string(),
                n => format!("{n} arguments"),
            };
            let msg = format!("{what} takes {}, {} given", count(params.len()), args.len());
            // A method call `x.m(…)` writes its receiver, argument 1, before the method's name:
            // its parentheses hold the rest (`Diag::method`).
            let (p, a) = (params.len().saturating_sub(1), args.len().saturating_sub(1));
            let method = format!("method {what} takes {}, {a} given", count(p));
            if let Some(i) = self.err_blamed(Rule::Arity, span, msg, Vec::new(), Blame::new()) {
                self.diags[i].method = Some(method);
            }
        }
        let mark = ctx.pending.len();
        let mut pending = Vec::new();
        let marks = ctx.reserve_operands(args);
        // R-EntryFact's facts (`Args::settled`): where the arguments begin, then again after
        // each argument whose evaluation may write, judged once it is checked, as the summaries
        // of the calls in it are then read.
        let settle = |out: &mut Args, flow: &Flow, ctx: &Ctx, from: usize| {
            out.settled = Some((flow.facts.clone(), ctx.ghosts.len(), from));
        };
        if seed.settle {
            settle(&mut out, flow, ctx, 0);
        }
        for (i, a) in args.iter().enumerate() {
            let deferred;
            let expected = match (types, params.get(i)) {
                (ArgTypes::Unknown, _) | (_, None) => None,
                (ArgTypes::Checked, p) => p,
                (ArgTypes::Deferred, Some(p)) => {
                    deferred = self.deferred_expected(p, seed, (params, &out.tys));
                    Some(&*deferred)
                }
            };
            let info = self.check_expr_expected(ctx, flow, a, expected);
            // Handed on, a closure runs where its body is not run at the call (W-ClosureBorrow
            // clause 6): no borrow may leave it there.
            if let (Some(Ty::Fn(..)), Some(c)) = (params.get(i), &info.closure)
                && c.borrows_out
            {
                let more = self.owns_instead(c.captured.iter().map(|(_, t)| t));
                let msg = format!(
                    "this closure returns or stores a borrow of the code it is written in, which is checked only where it is called by name: it cannot be handed on{more}"
                );
                self.err(Rule::ClosureBorrow, a.span, msg);
            }
            // Handed on, it is called where the code it is handed to cannot see what its exit
            // left in what it received (`leave_unit`): a loan its own write ended.
            // And so may what its body ended in what it captured, which it may run on again.
            if let (Some(Ty::Fn(..)), Some(c)) = (params.get(i), info.closure.clone()) {
                for e in c.ended.iter().chain(&c.captures_ended) {
                    self.report_ended(e);
                }
            }
            // Handed on, a closure is called with capabilities its holder supplies unseen here:
            // what it borrows of one capability parameter's state where another may be
            // entered is checked only at a call by name (R-Loan).
            if let (Some(Ty::Fn(..)), Some(c)) = (params.get(i), &info.closure)
                && c.pairs_own(false)
            {
                let msg = "this closure holds a borrow of one capability parameter's state where another may enter that instance; that is checked only where it is called by name, against the capabilities supplied, so it cannot be handed on";
                self.err(Rule::Loan, a.span, msg);
            }
            // Nor is what it holds of one where the backing of an owner it is handed runs.
            if let (Some(Ty::Fn(..)), Some(c)) = (params.get(i), &info.closure)
                && c.loans_params()
            {
                let msg = "this closure holds a loan of one of its capability parameters where the backing of an owner it is handed runs; that is checked only where it is called by name, against what is supplied, so it cannot be handed on";
                self.err(Rule::Loan, a.span, msg);
            }
            // Nor does its holder see that it hands an op of one parameter code entering another.
            if let (Some(Ty::Fn(..)), Some(c)) = (params.get(i), &info.closure)
                && c.pairs_own(true)
            {
                let msg = "this closure hands an op of one of its capability parameters a closure that may enter another: that they are two instances is checked only where it is called by name, against the capabilities supplied, so it cannot be handed on";
                self.err(Rule::NoReentry, a.span, msg);
            }
            // Nor that it hands an op code whose edges go through what the holder supplies
            // (R-Envelope clause 14).
            else if let (Some(Ty::Fn(..)), Some(c)) = (params.get(i), &info.closure)
                && c.keeps_params()
            {
                let msg = "this closure hands a `once` or `linear` op a callback that may suspend or abort, one of them through its own capability parameters: which `with` encloses which is checked only where it is called by name, against the capabilities supplied, so it cannot be handed on";
                self.err(Rule::Envelope, a.span, msg);
            }
            // R-ShapeStable: the callee takes its borrow parameters' storage for unique.
            if let Some(s) = ctx.nodes.shared
                && flow.reach(&info.origins).contains(&s)
            {
                let what = crate::syntax::call_arg(span, i + 1);
                let leaving = (&info.ty, Leaving::Value);
                self.shape_exit(ctx, leaving, &BTreeSet::from([s]), &what, a.span);
            }
            // Earlier arguments are held while later ones run.
            let held_at = ctx.pending.len();
            let label = || format!("argument {} of {}", i + 1, what.replace('`', ""));
            ctx.hold(flow, &info, label, a.span);
            pending.push(ctx.pending.get(held_at).copied());
            out.eff.join(info.eff);
            // W-FnValue: a fn-typed argument is a closure with a known summary, or a callback
            // parameter passed on as it is.
            if matches!(info.ty, Ty::Fn(..))
                && info.closure.is_none()
                && !matches!(&a.kind, ExprKind::Var(x) if ctx.callback_of(x).is_some())
            {
                self.err(
                    Rule::FnValue,
                    a.span,
                    "this fn value has no known summary: pass a closure literal, a closure bound by `let`, or a callback parameter; a closure chosen at run time is a boxed one, `Box<dyn Fn(…) -> …>`",
                );
            }
            let holds = info.closure.is_some() || self.has_mut_borrow(&info.ty);
            let writer = self.own_writer(ctx, a);
            if let Some(r) = ctx.place_root_local(a).filter(|_| holds) {
                // The callee runs once every argument is evaluated, so what it changes through
                // an `&mut` ends no borrow a later argument reads by (`handed`).
                let kept = matches!(info.ty, Ty::Borrow(Mutability::Mut, ..));
                // The argument's held copy writes through the same borrow.
                let held = ctx.pending.get(held_at).copied();
                let writers: Vec<usize> = writer
                    .into_iter()
                    .chain(held.filter(|_| writer.is_some()))
                    .chain(self.capture_writers(
                        ctx,
                        flow,
                        info.closure.as_deref(),
                        flow.origins(r),
                    ))
                    .collect();
                let written = self.callee_shapes(ctx, a, &info.ty);
                let written = written.filter(|_| info.closure.is_none());
                let shapes = (!kept).then_some((&writers[..], written));
                self.run_writes(ctx, flow, r, shapes, a.span);
            } else if holds && !matches!(info.ty, Ty::Fn(..) | Ty::Borrow(Mutability::Shared, ..)) {
                // One made here writes as a local holding it would; a mutex it lends is told of
                // by its footprint (`lock_ends_loans`).
                let ws = (Grain::Atoms, Writes::All);
                let to =
                    (self.value_writes(ctx, flow, (&None, &info.ty, &info.origins), ws)).named();
                let msg = || {
                    let i = crate::syntax::call_arg(span, i + 1);
                    format!(
                        "this writes, through the `&mut`s {i} holds, what a cross-thread child captures"
                    )
                };
                self.write_beside(ctx, flow, (&to, Some(&info.origins)), a.span, msg);
            }
            out.writers.push(writer);
            let at_literal = literal_value(a).then(|| {
                let origins: Vec<_> = (info.origins.iter())
                    .filter(|&&id| matches!(ctx.locals[id].kind, LocalKind::Var(_)))
                    .map(|&id| (id, flow.origins(id).clone()))
                    .collect();
                let locals = ctx.locals.len();
                // A `held` literal's copies are the task's from here on, and until the perform
                // hands it over only the pending argument holds what they borrow: a later
                // argument may not end that storage, though it may still use it, so this holds
                // what their loans reach and not the loans (R-Held clause 4).
                let copies = self.held_spots.contains(&a.id).then(|| {
                    let borrowed: BTreeSet<usize> = (origins.iter())
                        .filter(|(id, _)| self.copied_capture(&ctx.locals[*id]))
                        .flat_map(|(_, o)| o.iter().copied())
                        .collect();
                    let reached = (flow.reach(&borrowed).into_iter())
                        .filter(|&n| ctx.locals[n].kind != LocalKind::Loan)
                        .collect();
                    let id = ctx.locals.len();
                    let what = format!("the copies {} takes", label());
                    let l = LocalInfo::new(what, LocalKind::Pending, Ty::Unit, ctx.level, a.span);
                    ctx.locals.push(l);
                    flow.set(id, true);
                    flow.set_origins(&ctx.locals, id, reached);
                    ctx.pending.push(id);
                    (id, BTreeSet::new())
                });
                AtLiteral {
                    origins,
                    locals,
                    copies,
                }
            });
            out.at_literal.push(at_literal);
            out.closures.push(info.closure);
            // The storage an `&mut` argument points to, by its place: the borrows that place is
            // reached through (`*pp` of `&mut **pp`) are no storage the callee can store into.
            let lent = matches!(info.ty, Ty::Borrow(..))
                .then(|| self.lent_place(ctx, flow, a, (&info.ty, &info.origins)))
                .flatten();
            out.holders.push(match (&info.ty, &lent) {
                (Ty::Borrow(Mutability::Mut, t, _), Some(lp)) => self.landing(ctx, flow, lp, t),
                (t, _) => self.landing_past(ctx, flow, t, &info.origins),
            });
            out.lent.push(lent.map(|lp| lp.base));
            out.origins.push(info.origins);
            out.owners.push(info.owner);
            if types == ArgTypes::Checked
                && let Some(p) = params.get(i)
            {
                self.expect_ty(p, &info.ty, a.span);
            }
            out.tys.push(info.ty);
            if seed.settle && !self.inert(ctx, a) {
                settle(&mut out, flow, ctx, i + 1);
            }
            if seed.ensures {
                let read = args[i + 1..].iter().any(|x| !self.inert(ctx, x));
                let len = read.then(|| self.passed_len(ctx, flow, a, &out.tys[i]));
                out.lens.push(len.flatten());
            }
        }
        ctx.unreserve(marks);
        // A later argument may have changed a variant an earlier one borrows into.
        for (o, p) in out.origins.iter_mut().zip(&pending) {
            if let Some(p) = p {
                o.clone_from(flow.origins(*p));
            }
        }
        // A shared borrow read out of a place is no borrow of what it was held in.
        for (i, a) in args.iter().enumerate() {
            if let (Some(own), Ty::Borrow(Mutability::Shared, ..)) = (&out.lent[i], &out.tys[i])
                && a.is_place()
            {
                let there = flow.reach(own);
                let stands = |x: &usize| ctx.locals[*x].kind == LocalKind::Referent;
                out.origins[i].retain(|x| !stands(x) || there.contains(x));
            }
        }
        let literals = out.at_literal.iter_mut().flatten();
        for (id, o) in literals.filter_map(|l| l.copies.as_mut()) {
            o.clone_from(flow.origins(*id));
        }
        // The call takes them: they are no longer live at its own edges.
        ctx.release(flow, mark);
        // R-Escape: once all are evaluated, each must still have what it depends on, before
        // the activation and the handing below end what they end (a local depending on itself,
        // moved into the call, decision 13430); `args_deps` again after them.
        self.args_deps(ctx, flow, (&out, args), span);
        // R-Loan: its `&mut` operands are activated, writing what the callee's footprints say;
        // one handed for a shared parameter is the shared reborrow `&*a` (clause 14) and writes
        // nothing.
        let shared = |i: usize| {
            (params.get(i)).filter(|p| {
                types != ArgTypes::Unknown && matches!(p, Ty::Borrow(Mutability::Shared, ..))
            })
        };
        let mut tys = std::borrow::Cow::Borrowed(&out.tys[..]);
        for i in 0..tys.len() {
            if let Some(p) = shared(i)
                && tys[i] != *p
            {
                tys.to_mut()[i] = p.clone();
            }
        }
        let footed = (args, &tys[..], foots, keeps);
        self.activate_operands(ctx, flow, footed, &out.origins, what, span);
        let given = (held, keeps, foots);
        self.handed(ctx, flow, (&out, args, params), given, &seed, span);
        for (i, a) in args.iter().enumerate().skip(foots.len()) {
            self.note_operand(ctx, flow, (a, &out.tys[i], &out.origins[i]));
        }
        // R-Escape: a later argument may move or destroy what an earlier one depends on.
        self.args_deps(ctx, flow, (&out, args), span);
        for (i, (a, t)) in args.iter().zip(&out.tys).enumerate() {
            // One lying past an `&mut` the operand is or holds.
            let past = match t {
                Ty::Borrow(Mutability::Mut, u, _) => self.has_mut_borrow(u),
                t => self.has_mut_borrow(t),
            };
            // Nor does code here know where in it a slice that the callee stores starts.
            let sliced = match t {
                Ty::Borrow(_, u, _) => matches!(**u, Ty::Slice(_)) || self.carries_borrow(u),
                t => self.carries_borrow(t),
            };
            let kept = if past || sliced {
                // Asked only of an operand something lies behind, or that may hold a slice: it
                // walks the types beside it, and what the capabilities handed with it lend.
                let beside = |ctx: &Ctx| {
                    (out.tys.iter().enumerate()).any(|(j, t)| j != i && self.stored_through(t))
                        || (ctx.scoped_caps().map(|(_, c)| c))
                            .any(|c| c.node.is_some_and(|n| held.contains(&n)) && self.cap_holds(c))
                };
                let behind = |ctx: &Ctx, b: &BTreeSet<usize>| match past {
                    true => self.behind_mut(ctx, flow, b),
                    false => BTreeSet::new(),
                };
                ctx.kept_loan(flow, a, &out.origins[i], (behind, beside))
            } else {
                None
            };
            out.kept.push(kept);
        }
        out
    }

    /// Whether a callee handed a value of type `t` may store a borrow past it: at a holder
    /// position whose type can hold one (R-Store clause 14).
    fn stored_through(&self, t: &Ty) -> bool {
        (self.holder_positions(t).list.iter()).any(|p| self.carries_borrow(&p.ty))
    }

    /// `value_deps` of each evaluated argument of a call at `span`, with what to write where
    /// one reaches a local holding a borrow through its own `&mut` (`self_reborrow_note`), and
    /// of what a `held` literal's copies borrowed there (`AtLiteral::copies`).
    fn args_deps(&mut self, ctx: &Ctx, flow: &Flow, (out, args): (&Args, &[Expr]), span: Span) {
        for (i, ((t, o), a)) in out.tys.iter().zip(&out.origins).zip(args).enumerate() {
            let who = ctx.arg_name(a, i + 1, span);
            self.value_deps(ctx, flow, (t, o), &who, span);
            if let Some(Some(AtLiteral {
                copies: Some((_, c)),
                ..
            })) = out.at_literal.get(i)
            {
                let who = format!("the copy {who} took at its literal");
                self.value_deps(ctx, flow, (t, c), &who, span);
            }
        }
    }

    /// The type a callee handed argument `a`, of type `t`, changes the shapes of alone
    /// (R-ShapeStable clause 14): handed an `&mut` of storage holding no borrow, those inside that
    /// storage, as an assignment of it does. `None` where a raw-holding struct's field is lent,
    /// whose write may move its elements, or `a` is another value.
    fn callee_shapes<'t>(&self, ctx: &Ctx, a: &Expr, t: &'t Ty) -> Option<&'t Ty> {
        let raw = matches!(&a.kind, ExprKind::Borrow(_, p) if self.raw_step(ctx, p).is_some());
        match t {
            Ty::Borrow(Mutability::Mut, x, _) if !raw && !self.carries_borrow(x) => Some(x),
            _ => None,
        }
    }

    /// R-Spawn at a use: what it is handed runs together, so none may write what another
    /// reaches: the code receiving them may share that with a cross-thread task while writing
    /// it. Storage is locals and region storage, which a value reaches through the handles its
    /// type and what it reaches name, and a closure or instance writes as its code does
    /// (`held_puts`).
    /// Each `held` local (a capability's instance, a called closure) also runs here
    /// (`code_runs`). At a `perform` the instance's own code sees what its op's parameter types
    /// name, and its `with` judged what it writes against them (`install_handing`).
    fn handed(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (a, args, params): (&Args, &[Expr], &[Ty]),
        (held, keeps, foots): (&[usize], &[bool], &[&Footprint]),
        seed: &Seed<'_>,
        span: Span,
    ) {
        let mut given: Vec<Foot> = Vec::new();
        let mut glued: Vec<bool> = Vec::new();
        for ((c, t), o) in a.closures.iter().zip(&a.tys).zip(&a.origins) {
            // What it is handed by value it may destroy, running glue that writes region
            // storage through the handles the value holds and what its `&mut`s point to.
            let glue = self.drop_row(t);
            glued.push(!glue.glue.is_empty());
            self.glue_writes(ctx, flow, (&glue, t, o), span);
            let mut puts = (c.as_ref()).map_or_else(BTreeSet::new, |c| c.captured_puts.clone());
            puts.extend(glue.puts);
            let ws = (Grain::Atoms, Writes::Places);
            let writes = self.value_writes(ctx, flow, (c, t, o), ws).named();
            let mut beside_state = BTreeSet::new();
            if let Some(c) = c
                .as_deref()
                .filter(|c| c.puts.len() > c.captured_puts.len())
            {
                self.origin_regions(ctx, flow, (t, o), false, &mut beside_state);
                beside_state.retain(|r| c.puts.contains(r));
            }
            given.push(Foot {
                writes,
                puts,
                beside_state,
                ..Foot::default()
            });
        }
        // R-Loan: a closure handed on, or called here, may run here and write what it
        // captures (`run_ends_loans`), and a value holding an `&mut` or glue handed on by value
        // what its `&mut`s point to, through the callee or its glue (`writer_ends_loans`; an
        // `&mut` operand is `activate_operands`'s, by its footprint): every loan of that storage
        // ends but those the other operands hold (the handing check's) and those it writes
        // through.
        for (i, (((c, g), t), arg)) in
            (a.closures.iter().zip(&given).zip(&a.tys).zip(1..)).enumerate()
        {
            // A borrow writes nothing it is handed: an `&mut` operand is `activate_operands`'s,
            // and a shared borrow freezes what it reaches, an `&mut` held past a handle there
            // included (W-Type clause 15), but through the `&mut`s a `Mutex` payload there holds,
            // which code it is handed to writes under the lock (R-Loan clause 17).
            let locked = !seed.lockless
                && matches!(t, Ty::Borrow(Mutability::Shared, ..))
                && foots.get(i).is_none_or(|f| **f != *Footprint::NONE)
                && self.locks_mut(t);
            let writer = match t {
                Ty::Borrow(..) | Ty::Fn(..) => false,
                _ => glued[i] || self.has_mut_borrow(t),
            };
            if c.is_none() && !writer && !locked {
                continue;
            }
            let others: Vec<BTreeSet<usize>> = (a.origins.iter().enumerate())
                .filter(|&(j, _)| j != i)
                .map(|(_, o)| o.clone())
                .collect();
            let keep = ctx.operand_loans(flow, &others);
            if locked {
                let holders = self.lock_holders(ctx, flow, &a.origins[i]);
                let cause = format!(
                    "handing on argument {arg}, whose mutex's payload it may write through"
                );
                let mutex = (&a.origins[i], &holders);
                self.lock_ends_loans(ctx, flow, mutex, &keep, (cause, span));
                continue;
            }
            match c {
                Some(_) => {
                    let cause =
                        || format!("handing on the closure of argument {arg}, which writes it");
                    let c = &a.closures[i];
                    let direct = c.as_deref().map(ClosureSig::assigned).unwrap_or_default();
                    let ws = (Grain::Atoms, Writes::Lent);
                    let lent = (self.value_writes(ctx, flow, (c, t, &a.origins[i]), ws)).named();
                    let own = (&direct, &a.origins[i]);
                    self.run_ends_loans(ctx, flow, own, (&lent, &keep), cause, span);
                }
                None => {
                    let cause = || format!("handing on argument {arg}, which writes it");
                    let own = (&a.origins[i], &g.writes, &keep);
                    self.writer_ends_loans(ctx, flow, own, cause, span);
                }
            }
        }
        // What an argument reaches matters only beside a writer (`reaches` below).
        let writer = |w: &Foot| !w.writes.is_empty() || !w.puts.is_empty();
        if !held.is_empty() || given.iter().any(writer) {
            for (g, (t, o)) in given.iter_mut().zip(a.tys.iter().zip(&a.origins)) {
                g.reach = ctx.reach_atoms(flow, o);
                g.regions = self.reached_regions(ctx, flow, t, o);
            }
        }
        // R-ShapeStable: what an argument lets the callee write may change a shape, unless the
        // callee changes none behind its `&mut` (R-Footprint clause 4).
        for (i, ((c, t), g)) in a.closures.iter().zip(&a.tys).zip(&given).enumerate() {
            let kept = keeps_shapes(t, keeps.get(i));
            let variant = self.idx.writes_variant(t);
            if c.is_some() || (variant && !kept) {
                let mut writers: Vec<usize> =
                    (a.writers.get(i).copied().flatten().into_iter()).collect();
                writers.extend(self.capture_writers(ctx, flow, c.as_deref(), &a.origins[i]));
                // An operand writes below the place it lends, at its footprint's paths.
                let borrows = matches!(t, Ty::Borrow(Mutability::Mut, ..));
                let lent = (args.get(i).filter(|_| borrows))
                    .and_then(|x| self.operand_target(ctx, flow, x, (t, &a.origins[i])));
                let at = lent.map_or_else(Vec::new, |lp| {
                    let paths: Vec<&[Step]> = match foots.get(i) {
                        None | Some(Footprint::All) => vec![&[]],
                        Some(Footprint::Paths(ps)) => ps.iter().map(Vec::as_slice).collect(),
                    };
                    let below = |p: &&[Step]| {
                        let mut at = lp.clone();
                        at.path.extend_from_slice(p);
                        at.depth = Some(lp.path.len());
                        ctx.place_spots(&at)
                    };
                    paths.iter().flat_map(below).collect()
                });
                // Past that place, where the `&mut`s held there lend.
                let past = match (&c, borrows) {
                    (Some(_), _) => BTreeSet::new(),
                    (None, true) => ctx.held_exclusive(flow, &ctx.contents(flow, &a.origins[i])),
                    (None, false) => ctx.held_exclusive(flow, &a.origins[i]),
                };
                let written = (args.get(i).filter(|_| c.is_none()))
                    .and_then(|x| self.callee_shapes(ctx, x, t));
                self.retire_variants_by(ctx, flow, &g.writes, &writers, (written, (&at, &past)));
            }
        }
        // A capability's instance reaches region storage only through its state, which keeps
        // its token on this thread (R-SharedState): it reaches no storage a child may share.
        for &h in held {
            let writes = self.code_runs(ctx, flow, h);
            if !writes.is_empty() {
                self.write_beside(ctx, flow, (&writes, None), span, ctx.via(h));
            }
            let puts = ctx.held_puts(h);
            for r in puts.all {
                self.region_write(ctx, flow, r, span);
            }
            // A Δ_inst instance reaches nothing its handler's code received, as it writes none
            // (`held_writes`, R-Loan clause 27).
            let reach = match ctx.delta_nodes.contains(&h) {
                true => BTreeSet::from([h]),
                false => ctx.reach_atoms(flow, &BTreeSet::from([h])),
            };
            let seen = match seed.perform.is_some() {
                true => (ctx.caps().filter(|(_, c)| c.node == Some(h)))
                    .flat_map(|(_, c)| c.own_puts.iter().cloned())
                    .collect(),
                false => BTreeSet::new(),
            };
            given.push(Foot {
                reach,
                writes: (self.held_writes(ctx, flow, h, (Grain::Atoms, Writes::Places))).named(),
                regions: BTreeSet::new(),
                puts: puts.captured,
                beside_state: BTreeSet::new(),
                seen,
            });
        }
        // Nor does it see what the instance's state reaches where it runs code it is handed,
        // or hands a value on (R-Spawn clauses 25, 27). A boxed closure called here is handed
        // the instances its call gives it: what it captured lies beside what they write.
        let writer = |w: &Foot| !w.puts.is_empty() || !w.beside_state.is_empty();
        if given.iter().any(writer) {
            for (g, &h) in given[a.tys.len()..].iter_mut().zip(held) {
                let l = &ctx.locals[h];
                if let Some((_, c)) = ctx.scope_caps().find(|(_, c)| c.node == Some(h)) {
                    let runs = seed.perform.map(|(runs, _)| runs);
                    g.regions = self.instance_hands(ctx, flow, c, runs, &NO_NODES);
                } else if dyn_callee(l.ty()).is_some() {
                    g.regions = self.reached_regions(ctx, flow, l.ty(), flow.origins(h));
                }
            }
        }
        // R-Loan (Handing): an `&mut` or other writer handed beside a borrow of what it writes.
        // Two borrows lending places whose paths are apart share the storage those lie in only
        // as those places (`places_apart`), as their loans do (*Exclusivity*); so does a borrow
        // of a local with what that local's value lends (`content_place`).
        let places: Vec<Option<LoanPlace>> = if given.iter().any(|w| !w.writes.is_empty()) {
            (a.tys.iter().zip(&a.origins))
                .map(|(t, o)| ctx.handed_place(flow, t, o))
                .collect()
        } else {
            Vec::new()
        };
        let contents: Vec<Option<LoanPlace>> = (places.iter())
            .map(|p| p.as_ref().and_then(|p| self.content_place(ctx, flow, p)))
            .collect();
        let meet = |i: usize, j: usize, w: &Foot, g: &Foot| {
            // The mark of a parameter's borrow is no storage: what both reach through it is
            // beside it.
            let mut apart: BTreeSet<usize> = (g.reach.intersection(&w.writes))
                .filter(|&&x| ctx.locals[x].kind == LocalKind::Lent)
                .copied()
                .collect();
            let (pi, pj) = (
                places.get(i).and_then(Option::as_ref),
                places.get(j).and_then(Option::as_ref),
            );
            let (ci, cj) = (
                contents.get(i).and_then(Option::as_ref),
                contents.get(j).and_then(Option::as_ref),
            );
            for (p, q) in [(pi, pj), (pi, cj), (ci, pj)] {
                if let (Some(p), Some(q)) = (p, q) {
                    apart.extend(ctx.places_apart(flow, p, q));
                }
            }
            // An argument that neither is, holds nor borrows an owner writes no owner: one it
            // depends on lends the storage it writes, which the owner's own `Alloc` handles as
            // a region's (`puts`), as where the argument is a borrow taken here.
            if j >= a.tys.len()
                && let (Some(t), Some(None)) = (a.tys.get(i), a.closures.get(i))
                && !self.idx.may_carry(t)
            {
                let owner = |x: &&usize| matches!(ctx.locals[**x].ty(), Ty::Owner(..));
                apart.extend(g.reach.intersection(&w.writes).filter(owner).copied());
            }
            let meets = |apart: &BTreeSet<usize>| {
                if apart.is_empty() {
                    return self.atoms_meet(ctx, flow, &g.reach, &w.writes);
                }
                let reach = g.reach.difference(apart).copied().collect();
                let writes = w.writes.difference(apart).copied().collect();
                self.atoms_meet(ctx, flow, &reach, &writes)
            };
            // What an operand lends past a range of elements it reaches as that range alone
            // (`reach_atoms`), which keeps two ranges apart (R-Disjoint). Through one range, or two
            // that may share an element, both get to what the one writes there; so they do where the
            // one writes it through no range: by its name, as a closure may (decision 17376).
            let past_ranges = || {
                let ranges = |f: &Foot| -> BTreeSet<usize> {
                    (f.reach.iter().copied())
                        .filter(|&x| ctx.is_element(x))
                        .collect()
                };
                let to = ranges(g);
                if to.is_empty() {
                    return false;
                }
                // What it reaches there is the place it lends, and, past a borrow in that, what
                // the elements hold: a payload may keep what an earlier call stored (17377).
                let holds = |t: &Ty| match t {
                    Ty::Borrow(_, u, ..) => self.carries_borrow(u),
                    _ => true,
                };
                let mut lent = pj.map_or_else(BTreeSet::new, |p| p.base.clone());
                if pj.is_none() || a.tys.get(j).is_none_or(holds) {
                    lent.extend(ctx.contents(flow, &to));
                }
                let shared: Vec<usize> = (lent.iter().copied())
                    .filter(|x| {
                        w.writes.contains(x)
                            && !apart.contains(x)
                            && !ctx.loan_marker(*x)
                            && !ctx.is_element(*x)
                    })
                    .collect();
                if shared.is_empty() {
                    return false;
                }
                let from = ranges(w);
                let code = a.closures.get(i).and_then(Option::as_deref);
                let by_name = |x: usize| {
                    code.is_some_and(|c| {
                        (c.captured.iter()).any(
                            |(n, _)| matches!(ctx.lookup(n), Some(&Binding::Local(l)) if l == x),
                        )
                    })
                };
                let past = |x: usize| {
                    (from.iter()).any(|&r| ctx.contents(flow, &BTreeSet::from([r])).contains(&x))
                };
                shared.iter().any(|&x| by_name(x) || !past(x))
                    || self.atoms_meet(ctx, flow, &to, &from)
            };
            if past_ranges() {
                return true;
            }
            // What holds no `&mut` reaches storage written here by the loans it holds alone.
            let frozen = |j: usize| match (a.tys.get(j), a.closures.get(j)) {
                (Some(t), Some(None)) => !matches!(t, Ty::Fn(..)) && !self.has_mut_borrow(t),
                _ => false,
            };
            meets(&apart)
                && !(frozen(j) && {
                    let lent = pi.filter(|_| matches!(a.tys[i], Ty::Borrow(Mutability::Mut, ..)));
                    let both = g.reach.intersection(&w.writes).copied().collect();
                    let frozen = |t: &Ty| !self.has_mut_borrow(t);
                    apart.extend(ctx.held_apart(flow, lent, &both, &a.origins[j], frozen));
                    !meets(&apart)
                })
        };
        let meet = &meet;
        // Two that go different ways meet nowhere (clause 30).
        let by_ways = |i: usize, j: usize, w: &Foot, g: &Foot| {
            (a.origins.get(i).zip(a.origins.get(j)))
                .is_some_and(|(x, y)| self.ways_part(ctx, flow, (&w.writes, x), (&g.reach, y)))
                // Nor do two parts of one value, where neither comes to hold of the other
                // (clause 33).
                || seed.stored.is_some_and(|stored| {
                    let none = |i: usize, j| stored.get(&i).is_some_and(|from| !from.contains(j));
                    none(i, &j) && none(j, &i) && self.parts_handed(ctx, flow, (args, i, j))
                })
        };
        let by_ways = &by_ways;
        let pairs: Vec<(usize, usize)> = (given.iter().enumerate())
            .filter(|(_, w)| !w.writes.is_empty())
            .flat_map(|(i, w)| {
                (given.iter().enumerate())
                    .filter(move |&(j, g)| i != j && meet(i, j, w, g) && !by_ways(i, j, w, g))
                    .map(move |(j, _)| (i, j))
            })
            .collect();
        if let Some((&(i, j), rest)) = pairs.split_first() {
            let (msg, mut owned) =
                self.handing_message(ctx, flow, (a, held), (&given[i], &given[j]), (i, j, span));
            // One report for every pair that meets: it names a cause only where each pair has
            // that one, since one edit must remove every failure it reports.
            for &(i, j) in rest {
                let Some((p, _)) = &owned else { break };
                let (_, other) = self.handing_message(
                    ctx,
                    flow,
                    (a, held),
                    (&given[i], &given[j]),
                    (i, j, span),
                );
                if other.is_none_or(|(q, _)| q != *p) {
                    owned = None;
                }
            }
            self.err_owned((Rule::Loan, span), msg, (Vec::new(), Blame::new()), owned);
        }
        // R-Spawn: region storage is shared by the handles into it, so code writing a region
        // beside a handle into it may share that with a cross-thread child. Where both its
        // parameters' types name the region, a callback's signature included, the receiving
        // code sees them share it (clause 15; a callback's call writes what its signature
        // names, R-Unseen clause 2).
        let named = |i: usize, r: &Storage| {
            params.get(i).is_some_and(|p| {
                let mut out = BTreeSet::new();
                self.idx
                    .named_storage(p, self.scope.tparams.tps(), &mut out);
                out.contains(r)
            })
        };
        // Only an operand that puts into a region meets another (`puts` is empty for most).
        let mut putters = (given.iter().enumerate()).filter(|(_, w)| writer(w));
        let args = a.tys.len();
        // A callback given a capability takes what it captured for apart from what that one
        // writes, whatever its own type names.
        let beside = |j: usize, r: &Storage| match params.get(j) {
            Some(Ty::Fn(cb)) if seed.perform.is_some() && !cb.caps.is_empty() => false,
            _ => named(j, r),
        };
        // At a perform the clause sees its state written by what argument `i` says it writes.
        let state_seen = |i: usize, j: usize| {
            let seen = seed.perform.and_then(|(_, s)| s.get(i));
            j >= args && seen.copied().unwrap_or(false)
        };
        let shared = putters.any(|(i, w)| {
            (given.iter().enumerate()).any(|(j, g)| {
                let state = (j >= args).then_some(&w.beside_state).into_iter().flatten();
                i != j
                    && !state_seen(i, j)
                    && (w.puts.iter().chain(state)).any(|r| {
                        g.regions.contains(r)
                            && !((named(i, r) || w.seen.contains(r)) && beside(j, r))
                            && !self.operands_apart(ctx, flow, (a, held), (i, j), r)
                    })
            })
        });
        if shared {
            let msg = "this hands on a writer of region storage that something else it hands on reaches: the code receiving them may share it with a cross-thread child while writing it";
            self.err(Rule::Spawn, span, msg);
            return;
        }
        let who = |i: usize| crate::syntax::call_arg(span, i + 1);
        let handed = (&a.tys[..], &a.origins[..], &who as &dyn Fn(usize) -> String);
        let to = (held, seed.apart, seed.perform.is_some());
        self.owners_handed(ctx, flow, handed, to, span);
    }

    /// Whether operands `i` and `j` of a call are `&mut w.a` and `&mut w.b`, two fields of one
    /// storage reached by one name (R-Loan clause 33), neither holding a handle, which several
    /// may share. A place past a borrow that one of the two holds is no field of `w`.
    pub(super) fn parts_handed(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (args, i, j): (&[Expr], usize, usize),
    ) -> bool {
        let part = |k: usize| match &args.get(k)?.kind {
            ExprKind::Borrow(Mutability::Mut, p) => {
                let mut handles = BTreeSet::new();
                let t = self.pure_place(ctx, p)?.ty;
                self.idx
                    .handle_storage(&t, self.scope.tparams.tps(), &mut handles);
                let way = self.route(ctx, flow, p).filter(|_| handles.is_empty())?;
                Some((ctx.place_root_local(p)?, way))
            }
            _ => None,
        };
        (part(i).zip(part(j))).is_some_and(|((x, a), (y, b))| x == y && a.fields_part(&b))
    }

    /// Whether operands `i` and `j` of a use, which both reach region storage `r`, the first
    /// writing it, hold handles and borrows of different types there (`apart_in`).
    fn operands_apart(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (a, held): (&Args, &[usize]),
        (i, j): (usize, usize),
        r: &Storage,
    ) -> bool {
        let n = a.tys.len();
        let value = |k: usize| match k < n {
            true => apart::Reached {
                ty: &a.tys[k],
                origins: a.origins[k].clone(),
                enters: (a.closures[k].iter())
                    .flat_map(|c| c.eff.enters.iter().copied())
                    .collect(),
                past: BTreeSet::new(),
            },
            false => apart::Reached::instance(held[k - n]),
        };
        self.apart_in(ctx, flow, r, (&value(i), &value(j)))
    }

    /// Whether what the closure supplied for a callback parameter of type `t` captures lies
    /// apart from what the owners of the code receiving it write (R-Spawn clause 26): that code
    /// runs it on its own thread, and no release or allocation of its own runs inside, through
    /// an owner it hands it or a capability it makes for it (`makes`).
    fn runs_apart(&self, t: &Ty, held: bool, makes: bool) -> bool {
        quiet_callback(t, held)
            && !makes
            && matches!(t, Ty::Fn(cb) if !cb.params.iter().any(|p| self.idx.may_carry(p)))
    }

    /// R-Spawn clause 26, for the owners a use hands on (R-Owner clause 14): the code receiving
    /// one may run its backing, which it does not see, so to that code whatever else it is
    /// handed lies apart from what the backing's clauses write. A value that carries an owner
    /// is thus a writer of what its backings in view write, which nothing else handed may
    /// reach, nor a borrow or handle the value itself holds beside the owner. What a value
    /// reaches only through such a backing is the backing's own. A struct's `drop` is handed
    /// the destroyed value so. `who` names each value; `held` are the instances handed too, and
    /// `apart` says of each value whether it is a callback that runs apart (`runs_apart`).
    pub(super) fn owners_handed(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (tys, origins, who): HandedValues<'_>,
        (held, apart, perform): (&[usize], &[bool], bool),
        span: Span,
    ) {
        let mut past = BTreeSet::new();
        let mut writers: Vec<(usize, BTreeSet<Storage>, apart::Reached<'_>)> = Vec::new();
        for (i, (t, o)) in tys.iter().zip(origins).enumerate() {
            if matches!(t, Ty::Fn(..)) || !self.idx.may_carry(t) {
                continue;
            }
            let backs = ctx.backings(flow, o);
            let puts: BTreeSet<Storage> = (backs.iter())
                .flat_map(|b| b.reached_puts())
                .cloned()
                .collect();
            if !puts.is_empty() {
                past.extend(backs.iter().filter_map(|b| b.node));
                let backing = apart::Reached {
                    ty: &Ty::Unit,
                    origins: BTreeSet::new(),
                    enters: backs.iter().map(|b| b.uid).collect(),
                    past: BTreeSet::new(),
                };
                writers.push((i, puts, backing));
            }
        }
        if writers.is_empty() {
            return;
        }
        let tps = self.scope.tparams.tps();
        let mut reached: Vec<(String, BTreeSet<Storage>, apart::Reached<'_>)> = Vec::new();
        for (j, (t, o)) in tys.iter().zip(origins).enumerate() {
            // What a callback's signature names it may hand the code receiving it, wherever it
            // runs; what it captures, only where it does not run apart.
            let mut out = BTreeSet::new();
            self.idx.handle_storage(t, tps, &mut out);
            let mut value = apart::Reached {
                ty: t,
                origins: BTreeSet::new(),
                enters: BTreeSet::new(),
                past: BTreeSet::new(),
            };
            if !apart.get(j).copied().unwrap_or(false) && self.concrete_borrow(t) {
                // A borrow of an owner, or of a value whose one borrow it is, lies in no storage
                // an instance its own backing runs reaches: what depends on that instance is
                // stored nowhere that outlives it.
                let past: BTreeSet<usize> = match self.borrows_owner_alone(t) {
                    true => {
                        let backs = ctx.backings(flow, o);
                        let runs: BTreeSet<usize> =
                            (backs.iter()).flat_map(|b| b.entered()).collect();
                        let nodes: BTreeSet<usize> = (ctx.scope_caps())
                            .filter(|(_, c)| runs.contains(&c.uid))
                            .filter_map(|(_, c)| c.node)
                            .collect();
                        flow.reach(&nodes)
                            .into_iter()
                            .chain(past.iter().copied())
                            .collect()
                    }
                    false => past.clone(),
                };
                self.reach_past(ctx, flow, (o, &past), &mut out);
                (value.origins, value.past) = (o.clone(), past);
            }
            reached.push((who(j), out, value));
        }
        for (_, c) in ctx.scope_caps() {
            let Some(n) = c.node.filter(|n| held.contains(n) && !past.contains(n)) else {
                continue;
            };
            let out = self.instance_hands(ctx, flow, c, perform.then_some(true), &past);
            if !out.is_empty() {
                let value = apart::Reached {
                    past: past.clone(),
                    ..apart::Reached::instance(n)
                };
                reached.push((
                    format!("the capability `{}`", ctx.locals[n].label()),
                    out,
                    value,
                ));
            }
        }
        for &h in held
            .iter()
            .filter(|h| dyn_callee(ctx.locals[**h].ty()).is_some())
        {
            let (t, o) = (ctx.locals[h].ty(), flow.origins(h));
            let mut out = BTreeSet::new();
            self.reach_past(ctx, flow, (o, &past), &mut out);
            let value = apart::Reached {
                ty: t,
                origins: o.clone(),
                enters: BTreeSet::new(),
                past: past.clone(),
            };
            reached.push((format!("the box `{}`", ctx.locals[h].label()), out, value));
        }
        let met = writers.iter().find_map(|(i, puts, w)| {
            let (beside, by) = (reached.iter()).find_map(|(x, r, g)| {
                let by = (r.intersection(puts)).find(|s| !self.apart_in(ctx, flow, s, (w, g)))?;
                Some((x, by))
            })?;
            Some((who(*i), beside, by))
        });
        if let Some((owner, beside, by)) = met {
            let what = match by {
                Storage::Param(t) => format!("the storage behind `{t}`'s values"),
                Storage::Region(g) | Storage::Allocator(g) => format!("storage of region `{g}`"),
            };
            let (beside, it) = match *beside == owner {
                true => ("something else it holds", "it"),
                false => (beside.as_str(), "them"),
            };
            let msg = format!(
                "`{HERE}` hands on {owner}, which holds an owner whose allocator's clauses write {what}, together with {beside}, which reaches that storage too: the code receiving {it} takes the two for distinct storage, and may allocate through the owner or release it while it uses the other"
            );
            self.err(Rule::Spawn, span, msg);
        }
    }

    /// Whether `t` is a borrow of a value whose every borrow position is a region owner.
    fn borrows_owner_alone(&self, t: &Ty) -> bool {
        let Ty::Borrow(_, u, _) = t else {
            return false;
        };
        let mut positions = Vec::new();
        self.borrow_positions(u, &mut positions);
        !positions.is_empty() && positions.iter().all(|p| matches!(p, Ty::Owner(..)))
    }

    /// R-Loan *Handing*'s message for operand `i`, whose footprint `w` writes what operand
    /// `j`'s `g` reaches: each named as the author wrote the call (argument or capability), the
    /// storage they share, and the borrow an earlier store left that makes
    /// one reach the other. Returned with it, the type parameter not bound `owned` that makes
    /// them meet (`Diag::owned_bound`): either operand reaches what the other does only
    /// through values of it (`owned_path`).
    fn handing_message(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (a, held): (&Args, &[usize]),
        (w, g): (&Foot, &Foot),
        (i, j, call): (usize, usize, Span),
    ) -> (String, Option<(String, Span)>) {
        use std::fmt::Write;
        let n = a.tys.len();
        let who = |k: usize| match k < n {
            true => crate::syntax::call_arg(call, k + 1),
            false => format!("the capability `{}`", ctx.locals[held[k - n]].label()),
        };
        let name = |x: usize| format!("`{}`", ctx.locals[x].label().replace("__self", "self"));
        let list = |xs: &[usize]| xs.iter().map(|&x| name(x)).collect::<Vec<_>>().join(", ");
        let common: Vec<usize> = (g.reach.intersection(&w.writes))
            .copied()
            .filter(|&x| ctx.locals[x].kind != LocalKind::Frame && !ctx.shape_node(x))
            .collect();
        let mut msg = match common.as_slice() {
            [] => format!(
                "`{HERE}` hands on {}, which writes, together with {}, which borrows into what it writes",
                who(i),
                who(j)
            ),
            xs => format!(
                "`{HERE}` hands on {}, which may write {}, together with {}, which reaches {} too",
                who(i),
                list(xs),
                who(j),
                if xs.len() == 1 { "it" } else { "them" }
            ),
        };
        // Operand `k` reaches what the other one does (`other`) only inside values of a type
        // parameter not bound `owned`: the shared storage, or with none named, all the other
        // reaches or writes.
        let through = |k: usize, other: &BTreeSet<usize>| {
            let (t, o) = a.tys.get(k).zip(a.origins.get(k))?;
            let shared = |x: usize| match common.is_empty() {
                true => other.contains(&x),
                false => common.contains(&x),
            };
            self.owned_path(ctx, flow, (t, o), shared)
        };
        let owned = through(i, &g.reach).or_else(|| through(j, &w.writes));
        // What makes the writer reach the shared storage: a borrow of it some local holds.
        let holders: Vec<String> = (common.iter())
            .flat_map(|&x| {
                (w.writes.iter())
                    .filter(move |&&h| h != x && flow.origins(h).contains(&x))
                    .map(move |&h| format!("{} holds a borrow of {}", name(h), name(x)))
            })
            .take(2)
            .collect();
        if !holders.is_empty() {
            let _ = write!(
                msg,
                " ({}, stored there earlier: by a store, or by a call it was handed to with that value)",
                holders.join("; ")
            );
        }
        msg.push_str(": the code receiving them takes them for distinct storage");
        // A holder that borrows only in boxed closures: by type, since a `dyn` box marked `&`
        // may capture `&` copies (R-Dyn clause 3), as Rust's `Box<dyn Fn + 'a>`.
        let boxed = (common.iter()).find_map(|&x| {
            (w.writes.iter().chain(&g.reach))
                .filter(|&&h| h != x && flow.origins(h).contains(&x))
                .find_map(|&h| Some((h, x, self.dyn_holder(ctx.locals[h].ty())?)))
        });
        if let Some((h, x, f)) = boxed {
            let (h, x) = (name(h), name(x));
            let _ = write!(
                msg,
                "; {h} may hold a borrow of {x} only in {f}, whose boxed closures' type is marked `+ &` and so may capture `&` copies, so a call handed both may have left one there: drop the `+ &` if they capture no borrow, hand {h} and a borrow of {x} to separate calls, or keep the boxed closures in storage of their own"
            );
        } else {
            // What an earlier call may have kept of it, as no signature says that it does not.
            let lends = |l: &&usize| {
                (ctx.nodes.loans.get(l)).is_some_and(|l| common.iter().any(|x| l.base.contains(x)))
            };
            let kept = (g.reach.iter())
                .flat_map(|&h| flow.origins(h))
                .filter(lends)
                .find_map(|l| ctx.nodes.kept_by.get(l));
            if let Some(by) = kept {
                let them = if common.len() == 1 { "it" } else { "them" };
                let _ = write!(
                    msg,
                    "; {} reaches {them} by an earlier call of {by}",
                    who(j)
                );
            }
        }
        (msg, owned)
    }

    /// R-Store clause 17: the clauses of the capabilities `caps` a point hands code (a call, a
    /// perform, a `with`, a destruction), and of the instances they may run, may store what their
    /// handlers' fields borrow, and what the capabilities their handlers were given lend them,
    /// into each mutex payload that `origins`, of values of the types
    /// `tys`, or another of `caps` reaches: whatever the types the code between names them by,
    /// since a type parameter hides the `Mutex` and the clause, whose instance fixes it, sees it.
    pub(super) fn clauses_store(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (tys, origins): (&[Ty], &[BTreeSet<usize>]),
        caps: &[CapInfo],
        span: Span,
    ) {
        let run = |c: &CapInfo| caps.iter().any(|k| k.reach.contains_key(&c.uid));
        let mut instances: BTreeMap<usize, &CapInfo> = caps.iter().map(|c| (c.uid, c)).collect();
        instances.extend(
            (ctx.scope_caps())
                .filter(|(_, c)| run(c))
                .map(|(_, c)| (c.uid, c)),
        );
        // An instance depends on those it was given, which no field of it borrows.
        let given: BTreeSet<usize> = (instances.values())
            .filter(|c| run(c))
            .filter_map(|c| c.node)
            .collect();
        let stores: Vec<(usize, BTreeSet<usize>)> = (instances.values())
            .filter(|c| self.op_locks(&c.sig.effect, &c.sig.args))
            .filter_map(|c| {
                let borrowed =
                    (flow.origins(c.node?).iter().copied()).filter(|o| !given.contains(o));
                let mut held: BTreeSet<usize> = borrowed.collect();
                for (_, r) in (instances.iter()).filter(|(uid, _)| c.reach.contains_key(uid)) {
                    held.extend(self.lent_by(ctx, flow, r));
                }
                (!held.is_empty()).then_some((c.uid, held))
            })
            .collect();
        let holders = vec![Landed::new(); tys.len()];
        let lent = vec![None; tys.len()];
        let parts = (tys, &holders[..], origins, &lent[..]);
        let handed = vec![BTreeSet::new(); tys.len()];
        for (uid, stored) in stores {
            // What it lends itself its `with` and its own clauses' check land there.
            let others: Vec<CapInfo> = caps.iter().filter(|c| c.uid != uid).cloned().collect();
            let landing = (&others[..], true, &BTreeMap::new());
            self.write_back_owned(ctx, flow, parts, (&handed, &stored), &[], landing, span);
        }
    }

    /// What the ops of capability `c` may hand code that performs them: of its state, of what its
    /// handler's fields borrow and of what it was given (`declared_result`).
    fn lent_by(&self, ctx: &Ctx, flow: &Flow, c: &CapInfo) -> BTreeSet<usize> {
        let trait_row = (self.idx.is_trait_effect(&c.sig.effect)).then_some(&c.sig.row);
        let Some(e) = self.idx.effect_decl(&c.sig.effect) else {
            return BTreeSet::new();
        };
        (e.ops.iter())
            .filter_map(|o| self.op_subst(&c.sig.effect, &c.sig.args, &o.name))
            .flat_map(|d| {
                let provider = match &c.results {
                    Some(m) => OpProvider::Known(m),
                    None => OpProvider::Any(trait_row),
                };
                ctx.op_deps(flow, c, self.declared_result(provider, &c.sig.effect, &d))
            })
            .collect()
    }

    /// Whether an op of `effect` at `args` hands its clause a `Mutex` whose payload can hold a
    /// borrow: only then may the clause store one there.
    fn op_locks(&self, effect: &str, args: &[Ty]) -> bool {
        (self.idx.effect_decl(effect)).is_some_and(|e| {
            (e.ops.iter())
                .filter_map(|o| self.op_subst(effect, args, &o.name))
                .flat_map(|d| d.params)
                .any(|p| {
                    (self.holder_positions(&p.ty).list.iter())
                        .any(|h| h.kind == PosKind::Lock && self.carries_borrow(&h.ty))
                })
        })
    }

    /// R-Store across a call, at an op's `&mut` arguments: `write_back_owned` handing no
    /// owners and supplying no capability.
    fn write_back(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        parts: WriteBack<'_>,
        handed: (&[BTreeSet<usize>], &BTreeSet<usize>),
        span: Span,
    ) {
        let landing = (&[][..], false, &BTreeMap::new());
        self.write_back_owned(ctx, flow, parts, handed, &[], landing, span);
    }

    /// Where code handed a value of type `t` holding `held` stores through it, one dereference
    /// (`written_past`): the storage each such store lands in (`landing`).
    fn landing_past(&self, ctx: &Ctx, flow: &Flow, t: &Ty, held: &BTreeSet<usize>) -> Landed {
        (self.written_past(ctx, flow, t, held).into_iter())
            .flat_map(|(x, at)| match at {
                Some(at) => {
                    let lp = LoanPlace {
                        base: BTreeSet::from([x]),
                        ..Default::default()
                    };
                    self.landing(ctx, flow, &lp, &at)
                }
                None => Landed::from([(x, None)]),
            })
            .collect()
    }

    /// What an op result of capability `c` that code handed it answers with may borrow of the
    /// instance (`Ctx::op_deps`): over all its ops, by its clauses where they are known here
    /// (R-HandOut clause 3); else its state and those of its Δ_inst.
    fn instance_lends(&self, ctx: &Ctx, flow: &Flow, c: &CapInfo) -> BTreeSet<usize> {
        let (Some(m), Some(e)) = (&c.results, self.idx.effect_decl(&c.sig.effect)) else {
            let own = c.state.or(c.node).into_iter();
            return own.chain(ctx.states_of(&c.reach)).collect();
        };
        (e.ops.iter())
            .filter_map(|o| self.op_subst(&c.sig.effect, &c.sig.args, &o.name))
            .map(|o| self.declared_result(OpProvider::Known(m), &c.sig.effect, &o))
            .flat_map(|r| ctx.op_deps(flow, c, r))
            .collect()
    }

    /// `unseen_store` of a mutex's payload, of type `t`, that `holder` holds, at a lock whose
    /// body may store in one part of it a borrow of another. Of a payload that is an `&mut`, the
    /// parts are those of what it points to.
    fn payload_store(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (t, holder): (&Ty, &BTreeSet<usize>),
        span: Span,
    ) {
        let mut held: BTreeSet<usize> = (holder.iter())
            .flat_map(|&h| flow.origins(h).iter().copied())
            .collect();
        let mut t = t;
        while let Ty::Borrow(Mutability::Mut, to, _) = t {
            held = (held.iter().filter(|&&x| !ctx.loan_marker(x)))
                .flat_map(|&x| ctx.held_in(flow, x).into_owned())
                .collect();
            t = to;
        }
        let lands = [self.landing_past(ctx, flow, t, &held)];
        let parts = (
            std::slice::from_ref(t),
            &lands[..],
            &[held][..],
            &[None][..],
        );
        self.unseen_store(ctx, flow, parts, &|_| true, span);
    }

    /// Whether the body of the closure of type `t` may store in one of its captures a borrow of
    /// another (R-Store clause 18); `None` where `t` is no closure's.
    fn closure_stores_within(&mut self, t: &Ty) -> Option<bool> {
        let Ty::Named(n, ..) = t else { return None };
        if !n.starts_with(crate::syntax::CLOSURE_STRUCT) {
            return None;
        }
        let h = self.idx.closure_handler(n);
        let own = |x: &Option<(String, usize)>| matches!(x, Some((_, 0)));
        Some(h.is_none_or(|h| self.handler_summary(h).within.iter().any(own)))
    }

    /// R-Store clause 18 where the code run is not seen here (an op's clause, a `fn` value's
    /// body): what each argument points to may gain what that argument itself brings. One
    /// whose storage holds no `&mut` gains nothing new: what it holds freezes all it reaches.
    /// Nor does a type parameter's value: this code sees no storage in it, and says of its own
    /// parameter of one that it may (`InstSummary::gains`). `stores`: whether it may in argument
    /// `i`, where its code is known.
    fn unseen_store(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        parts: WriteBack<'_>,
        stores: &dyn Fn(usize) -> bool,
        span: Span,
    ) {
        let reached: Vec<BTreeSet<usize>> = (parts.2.iter().zip(parts.0).enumerate())
            .map(|(i, (o, t))| match t {
                _ if !stores(i) => BTreeSet::new(),
                Ty::Borrow(_, p, _) if matches!(**p, Ty::Param(_)) || !self.has_mut_borrow(p) => {
                    BTreeSet::new()
                }
                Ty::Fn(..) | Ty::Param(_) => BTreeSet::new(),
                _ => ctx.reach_handed(flow, o),
            })
            .collect();
        let alone = (0..reached.len())
            .map(|i| (i, BTreeSet::from([i])))
            .collect();
        let (handed, landing) = ((&reached[..], &BTreeSet::new()), (&[][..], false, &alone));
        self.write_back_owned(ctx, flow, parts, handed, &[], landing, span);
    }

    /// R-Store across a call (clauses 4, 14, 15), the one landing: the callee may store what
    /// the call hands (`handed`, one set per argument, and `extra`; argument `j` also hands the
    /// region owners `owners[j]`, of which storage keeps what a value of its type keeps,
    /// R-Escape clause 1) at every holder position of each argument's type and of each
    /// capability it is supplied (`caps`), so the storage each position names here gains it:
    /// - an argument's `&mut` pointee, through its holders, typed by the pointee: not the place
    ///   the argument points to (its `lent` storage, or one a closure's capture may have been
    ///   given, `Loan::repoint`) nor the storage its place is reached
    ///   through, their loans, nor, for an `&mut`, the shapes that place lies in, when only
    ///   that argument hands them: no callee leaves an `&mut` parameter's referent holding a
    ///   borrow of itself (R-Loan at its exits), and none reaches through its argument the
    ///   borrows that argument was reached through (decision 1541);
    /// - where the call may lock (`locks`: a `Lock`, unseen clauses), each mutex payload an
    ///   argument reaches in place (`lock_holders`), whatever its parameter types (a trait
    ///   method of a type parameter's bound hands out an `&Mutex`, decision 14888), but what only
    ///   that argument hands on its way there, which no callee leaves in the payload (a loan of
    ///   it is refused where the callee stores it, `run_closure_here`); a `fn` value is no
    ///   storage a callee reaches;
    /// - past a handle such storage holds in place, its payload's mutex (decision 15321): an
    ///   `Rc` or `Arc` cell takes no borrow (clause 2), a `Ref` target or `Gen` node is its
    ///   region's storage (clause 3);
    /// - each supplied capability's lent storage (`op_handouts`, the frontier of what each type
    ///   an op hands out borrows here): what the arguments reach, the owners of their regions
    ///   and what every such storage reaches, but an instance or state installed here, which
    ///   stands for that storage (decision 15320).
    ///
    /// A mutex payload keeps of what it is handed only what its type may (`takes`). Storage
    /// gains nothing it already points at that only that argument hands (decision 724).
    #[allow(clippy::too_many_arguments)]
    fn write_back_owned(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (tys, holders, origins, lent): WriteBack<'_>,
        (handed, extra): (&[BTreeSet<usize>], &BTreeSet<usize>),
        owners: &[BTreeSet<usize>],
        (caps, locks, gains): (&[CapInfo], bool, &BTreeMap<usize, BTreeSet<usize>>),
        span: Span,
    ) {
        type Sources<'s> = (&'s [Ty], &'s [BTreeSet<usize>], &'s BTreeSet<usize>);
        /// What of `held` a payload of type `payload` may keep: all of it where it holds a
        /// borrow its type shows (`concrete_borrow`); else, where it holds borrows only inside
        /// values of this code's type parameters not bound `owned`, what an argument whose type
        /// names one of them hands, or the call hands besides (a callee makes such a value only
        /// out of one it is handed: the parameter is opaque to it, R-OverflowFact clause 7;
        /// decisions 1844, 15321); else nothing.
        fn takes(
            this: &Checker<'_>,
            payload: &Ty,
            held: &BTreeSet<usize>,
            (tys, handed, extra): Sources<'_>,
        ) -> BTreeSet<usize> {
            if this.concrete_borrow(payload) {
                return held.clone();
            }
            let mut opened = Vec::new();
            super::tywalk::ty_params(payload, &mut opened);
            opened
                .retain(|p| (this.scope.tparams.iter()).any(|tp| !tp.bound.owned && tp.name == *p));
            if opened.is_empty() {
                return BTreeSet::new();
            }
            let names_opened = |t: &Ty| {
                let mut named = Vec::new();
                super::tywalk::ty_params(t, &mut named);
                named.iter().any(|n| opened.contains(n))
            };
            (held.iter().copied())
                .filter(|o| {
                    extra.contains(o)
                        || (handed.iter().enumerate())
                            .any(|(j, s)| s.contains(o) && tys.get(j).is_none_or(names_opened))
                })
                .collect()
        }
        /// The mutexes past a handle the storage `from` reaches holds in place (its unlent
        /// `Lock` positions under a handle), each with its handle, payload and what of `stored`
        /// a store into it keeps. A type parameter's or an answer's value is not walked: the
        /// code holding it sees no `Mutex` inside it (R-OverflowFact clause 7).
        fn cells(
            this: &Checker<'_>,
            (ctx, flow): (&Ctx, &Flow),
            from: &Landed,
            stored: &BTreeSet<usize>,
            sources: Sources<'_>,
            out: &mut Vec<(Ty, Ty, BTreeSet<usize>)>,
        ) {
            if stored.is_empty() {
                return;
            }
            for (x, at) in this.store_reach(ctx, flow, from) {
                let l = &ctx.locals[x];
                let st = match (l.kind, l.ty()) {
                    (LocalKind::Var(_) | LocalKind::SelfField { .. }, t) => {
                        at.as_ref().unwrap_or(t)
                    }
                    (LocalKind::Referent, Ty::Borrow(_, t, _)) => at.as_ref().unwrap_or(t),
                    _ => continue,
                };
                let typed = at.as_ref().or(ctx.stood_ty(x));
                let mut held: BTreeSet<usize> = (stored.iter().copied())
                    .filter(|&o| this.may_hold(ctx, flow, typed, o))
                    .collect();
                ctx.keep_starts(stored, &mut held);
                if held.is_empty() {
                    continue;
                }
                // A mutex reached by the type of a borrow of it lies past the handle the
                // storage's own type says.
                let reached = this.holder_positions(st);
                let past = (at.as_ref().and(ctx.stood_ty(x)))
                    .filter(|_| reached.locks_in_place().next().is_some())
                    .map(|own| this.holder_positions(own));
                let past = past.iter().flat_map(|own| &own.list).filter(|p| {
                    let borrow = Ty::Borrow(Mutability::Shared, Box::new(st.clone()), None);
                    p.kind == PosKind::Lock
                        && this
                            .idx
                            .may_borrow_into(&borrow, &Ty::Mutex(Box::new(p.ty.clone())))
                });
                for p in reached.list.iter().chain(past) {
                    let (PosKind::Lock, false, Some(h)) = (p.kind, p.lent, &p.handle) else {
                        continue;
                    };
                    if !this.carries_borrow(&p.ty) {
                        continue;
                    }
                    let kept = takes(this, &p.ty, &held, sources);
                    if !kept.is_empty() {
                        out.push((h.clone(), p.ty.clone(), kept));
                    }
                }
            }
        }
        let mut past_handles: Vec<(Ty, Ty, BTreeSet<usize>)> = Vec::new();
        let any_handed = !extra.is_empty()
            || !handed.iter().all(BTreeSet::is_empty)
            || !owners.iter().all(BTreeSet::is_empty);
        // Whether the callee may store in one part of what each argument brings a borrow of
        // another: where its summary says, or nothing does, and it has parts to store between
        // (`borrows_beside`).
        let within: Vec<bool> = (tys.iter().enumerate())
            .map(|(i, t)| {
                any_handed
                    && gains.get(&i).is_none_or(|from| from.contains(&i))
                    && self.idx.borrows_beside(t)
            })
            .collect();
        // An argument's `&mut` pointees.
        for (i, ((t, h), o)) in
            (tys.iter().zip(holders).zip(origins).enumerate()).filter(|_| any_handed)
        {
            if !self.has_mut_borrow(t) {
                continue;
            }
            let into = match t {
                Ty::Borrow(_, p, _) => &**p,
                t => t,
            };
            // Of a closure, whose captures no code but its body sees, only where that does; of a
            // mutex among them it does not say (below).
            let within = within[i] && self.closure_stores_within(into) != Some(false);
            // An argument whose borrows are all shared hands an `&mut`'s storage none.
            let holds = self.has_mut_borrow(into);
            let unlike = |j: usize| {
                holds && j != i && (tys.get(j)).is_some_and(|t| self.idx.borrows_unlike(t, into))
            };
            let stored = |j: usize| match j == i {
                true => within,
                false => gains.get(&i).is_none_or(|from| from.contains(&j)),
            };
            let handed: Vec<BTreeSet<usize>> = (handed.iter().enumerate())
                .map(|(j, s)| {
                    if !stored(j) {
                        // The instances an owner came from are no borrow of a part of it: they say
                        // whose code it runs (R-BoundSupply clause 2).
                        let runs = |o: &usize| ctx.locals[*o].kind == LocalKind::Instance;
                        return match j == i && self.idx.holds_owner(into) {
                            true => s.iter().copied().filter(runs).collect(),
                            false => BTreeSet::new(),
                        };
                    }
                    let mut kept = owners.get(j).cloned().unwrap_or_default();
                    self.keep_origins(ctx, into, &mut kept);
                    if !unlike(j) {
                        kept.extend(s.iter().copied());
                    }
                    kept
                })
                .collect();
            let (own, shapes) = self.pointed(ctx, flow, t, o, lent.get(i));
            let only_here = |o: usize| {
                !extra.contains(&o)
                    && (handed.iter().enumerate()).all(|(j, s)| j == i || !s.contains(&o))
            };
            let given = |o: usize| ctx.may_hold_only(&o);
            // A value of several pointers may hand what one points at to another.
            let each = within && !matches!(t, Ty::Param(_));
            let several = each && !matches!(t, Ty::Borrow(..));
            // Of what lies behind its place, one part may be stored in another: each is asked what
            // it holds (`Again::within`). The place is storage an `into` lies in, and, where none
            // says so, storage whose type may hide one.
            let lies = |x: &usize| ctx.stood_ty(*x).and_then(|st| self.idx.stores(st, into));
            let found = each && own.iter().any(|x| lies(x) == Some(true));
            let past = |x: &usize| lies(x).map_or(found, |here| !here);
            let behind = (ctx.own_loans(flow, o).into_iter().filter(|_| each))
                .flat_map(|l| ctx.nodes.loans[&l].behind.iter().copied())
                .filter(past)
                .collect();
            let place = &own - &behind;
            let itself = |o: usize| !several && ctx.points_at((&place, &shapes), o) || given(o);
            let kept: BTreeSet<usize> = (handed.iter().flatten().chain(extra).copied())
                .filter(|&o| !itself(o) || !only_here(o))
                .collect();
            // What the argument's own storage already points at, only it hands: a callee
            // storing it there again stores nothing new (the holder's re-point targets in a
            // closure are not stores of them, decision 724).
            let again: BTreeSet<usize> = (kept.iter().copied())
                .filter(|_| !several)
                .filter(|&o| only_here(o) && own.iter().any(|&x| flow.origins(x).contains(&o)))
                .collect();
            let fresh: BTreeSet<usize> = kept.difference(&again).copied().collect();
            let sources = (tys, &handed[..], extra);
            cells(self, (ctx, flow), h, &fresh, sources, &mut past_handles);
            let alone: BTreeSet<usize> = (kept.iter().copied())
                .filter(|&o| each && only_here(o))
                .collect();
            let held = !again.is_empty() || !alone.is_empty();
            let again = held.then_some(super::expr::Again {
                holders: &own,
                origins: &again,
                within: &alone,
            });
            // Such a store is this code's own too, for its summary to say, though what the
            // storage holds already it does not gain; storage that holds no `&mut` gains none
            // (`unseen_store`), and past a handle no code stores a borrow unseen (clause 2).
            let in_place = {
                let at = self.holder_positions(t);
                (at.list.iter()).any(|p| p.kind == PosKind::Mut && p.handle.is_none())
            };
            // Drop glue stores no borrow past `self` (`assign`), by a callee either: what it
            // points to is the caller's, who sees no call.
            let own = |x: usize| ctx.handler_storage(x) || ctx.self_stands.contains(&x);
            if ctx.self_ty.is_some() && in_place {
                // One of this code's own storage `gain_origins` names.
                let stored = |o: usize| {
                    let base = ctx.nodes.loans.get(&o).into_iter().flat_map(|l| &l.base);
                    let reached = flow.reach(&base.copied().chain([o]).collect());
                    (ctx.left_behind(flow, reached.into_iter(), OpResult::default())).is_none()
                };
                // An owner's region names what its type shows (`concrete_borrow`).
                let past = |(x, at): &(usize, Option<Ty>)| {
                    let typed = at.as_ref().or(ctx.stood_ty(*x));
                    own(*x)
                        && typed.is_none_or(|t| self.concrete_borrow(t) || self.idx.opaque_in(t))
                        && (kept.iter()).any(|&o| stored(o) && self.may_hold(ctx, flow, typed, o))
                };
                if self.store_reach(ctx, flow, h).iter().any(past) {
                    let msg = "a borrow is stored outside local storage, where its origin cannot be confined";
                    self.err(Rule::Store, span, msg);
                }
            }
            if within && holds && handed.get(i).is_some_and(|s| !s.is_empty()) {
                for (x, _) in self.store_reach(ctx, flow, h) {
                    if !ctx.stored_into(x) {
                        continue;
                    }
                    flow.record_stores(x, &BTreeSet::from([x]), span, false);
                    // A closure whose callee stores in what it captured is not handed on
                    // (W-ClosureBorrow), as one that does so itself (`gain_origins`).
                    if in_place
                        && ctx.locals[x].captured
                        && let Some(n) = &ctx.closure_stores
                    {
                        n.set(n.get() + 1);
                    }
                }
            }
            self.add_origins(ctx, flow, h, &kept, again, span);
        }
        // Mutex payloads an argument reaches, where the call may lock.
        let all: BTreeSet<usize> = handed.iter().flatten().chain(extra).copied().collect();
        for (i, (t, o)) in (tys.iter().zip(origins).enumerate()).filter(|_| locks && any_handed) {
            if matches!(t, Ty::Fn(..)) {
                continue;
            }
            let only_here = |x: usize| {
                !extra.contains(&x)
                    && (handed.iter().enumerate()).all(|(j, s)| j == i || !s.contains(&x))
            };
            let sources = (tys, handed, extra);
            let stored: BTreeSet<usize> = all.iter().copied().filter(|&x| !only_here(x)).collect();
            let from = o.iter().map(|&x| (x, None)).collect();
            cells(
                self,
                (ctx, flow),
                &from,
                &stored,
                sources,
                &mut past_handles,
            );
            for h in self.lock_holders(ctx, flow, o) {
                // A by-value parameter's referent stands for what each borrow in it points to.
                let mut held_tys = Vec::new();
                match (ctx.locals[h].kind, ctx.locals[h].ty()) {
                    (LocalKind::Referent, Ty::Borrow(_, t, _)) => held_tys.push((**t).clone()),
                    (LocalKind::Referent, t) => {
                        self.borrow_positions(t, &mut held_tys);
                        for b in &mut held_tys {
                            if let Ty::Borrow(_, t, _) = b {
                                *b = (**t).clone();
                            }
                        }
                        held_tys.push(t.clone());
                    }
                    (_, t) => held_tys.push(t.clone()),
                }
                // Storage with no type of its own (handler or capability state, `*self`) is typed by the
                // argument's positions as the call instantiates them: an op, or a trait method
                // of a type parameter's bound, may have handed out its mutex (decision 14888).
                // A type parameter's value keeps its opaque type: no position inside it.
                let untyped = ctx.self_deps == Some(h)
                    || matches!(
                        ctx.locals[h].kind,
                        LocalKind::State | LocalKind::SelfState | LocalKind::Frame
                    );
                let positions: Vec<Ty> = match untyped {
                    true => (self.holder_positions(t).list.iter())
                        .filter(|p| p.kind == PosKind::Lock)
                        .map(|p| p.ty.clone())
                        .collect(),
                    false => (held_tys.iter())
                        .flat_map(|t| {
                            let own = self.holder_positions(t);
                            own.locks_in_place().cloned().collect::<Vec<_>>()
                        })
                        .collect(),
                };
                // A type parameter's value held in place lends, to a trait op of a supplied
                // capability without declared origins that its borrow-carrying parameters
                // hand it to, what that op's result shows (R-HandOut clause 7): a callee
                // handed the capability may lock there.
                let elided: Vec<Ty> = (held_tys.iter())
                    .filter(|t| self.holder_positions(t).opaque)
                    .flat_map(|t| caps.iter().flat_map(|c| self.elided_locks(c, t)))
                    .collect();
                let payloads: Vec<&Ty> = (positions.iter().chain(&elided))
                    .filter(|p| self.carries_borrow(p))
                    .collect();
                if payloads.is_empty() {
                    continue;
                }
                // What the callee stores in one part of the payload of another, under the lock,
                // as the code that locks here does.
                if within[i] {
                    for p in &positions {
                        self.payload_store(ctx, flow, (p, &BTreeSet::from([h])), span);
                    }
                }
                let leads = |x: usize| flow.reach(&BTreeSet::from([x])).contains(&h);
                let on_way = |x: usize| {
                    only_here(x)
                        && (leads(x)
                            || (ctx.nodes.loans.get(&x))
                                .is_some_and(|l| l.base.iter().any(|&b| leads(b))))
                };
                // An opaque value's type says nothing of what an elided payload may hold: its
                // type does (`takes`).
                let typed =
                    |x: usize| !elided.is_empty() || self.may_hold(ctx, flow, ctx.stood_ty(h), x);
                let held: BTreeSet<usize> = (all.iter().copied())
                    .filter(|&x| !on_way(x) && typed(x))
                    .filter(|&x| within[i] || !only_here(x))
                    .collect();
                let kept: BTreeSet<usize> = (payloads.iter())
                    .flat_map(|p| takes(self, p, &held, sources))
                    .collect();
                // What an elided payload whose borrow `owned` on the holder's parameter does
                // not close keeps, the holder holds whatever that bound says: no `owned` cause
                // of it (`Flow::elided_gains`, decision 15525). What an argument holding a
                // borrow only inside values of that parameter hands (`mk(&y)` as a `T`),
                // `owned` closes, whatever else the payload holds.
                let param = match &held_tys[..] {
                    [t] => self.borrow_only_in_param(t).map(|(q, _)| q),
                    _ => None,
                };
                let open = |t: &Ty| self.borrow_only_in_param(t).map(|(q, _)| q) != param;
                let unclosed_held: BTreeSet<usize> = (held.iter().copied())
                    .filter(|x| {
                        param.is_none()
                            || extra.contains(x)
                            || (handed.iter().zip(tys)).any(|(s, t)| s.contains(x) && open(t))
                    })
                    .collect();
                let unclosed: BTreeSet<usize> = (elided.iter())
                    .filter(|p| self.carries_borrow(p) && open(p))
                    .flat_map(|p| takes(self, p, &unclosed_held, sources))
                    .collect();
                // Where what `owned` does not close reaches storage of this code, the holder
                // stays reported at this call whatever the bound says: no `owned` cause of
                // anything this call gives it (review of decision 15527: `gq(&t, &y)` with a
                // payload `Option<&P>`).
                let none = OpResult::default();
                let unclosed_reach = flow.reach(&unclosed);
                let unclosed_left =
                    (ctx.left_behind(flow, unclosed_reach.iter().copied(), none)).is_some();
                // A received opaque value's elided payload is the caller's storage, which only
                // gains and which no exit check sees through the `&` it came by: judged here,
                // as handler storage is (R-Store clause 6). Where that storage is a value whose
                // type holds borrows only inside a type parameter's values (`t: T`, `W<T>`, not
                // what a `&T` points to), `owned` on it leaves its bound's op no borrow to hand,
                // unless what it does not close reaches storage of this code.
                if !elided.is_empty() && ctx.locals[h].kind == LocalKind::Referent {
                    let reached = flow.reach(&kept);
                    if let Some(o) = ctx.left_behind(flow, reached.iter().copied(), none) {
                        let msg = format!(
                            "this call may store a borrow of {} into a `Mutex` that a trait op of the bound of `{}` hands out, storage that outlives this code",
                            ctx.storage_label(o),
                            ctx.locals[h].ty()
                        );
                        let owned = (self.borrow_only_in_param(ctx.locals[h].ty()))
                            .filter(|_| !unclosed_left);
                        let blame = (Vec::new(), Blame::new());
                        self.err_owned((Rule::Store, span), msg, blame, owned);
                    }
                }
                // A capability's state may stand for storage `self` borrows: glue stores none there
                // whatever that has.
                if elided.is_empty() {
                    self.glue_store(ctx, flow, h, &kept, span);
                }
                // What the payload already reaches it gains nothing from (decision 724). Storage
                // that only gains is judged by what is stored there, on every pass of a loop: the
                // last, which reports, finds there what the one before stored.
                let has = match ctx.only_gains(h) {
                    true => BTreeSet::new(),
                    false => flow.reach(&BTreeSet::from([h])),
                };
                let kept = &kept - &has;
                let unclosed = &unclosed - &has;
                if !kept.is_empty() {
                    let gains = match unclosed_left {
                        true => unclosed.union(&kept).copied().collect(),
                        false => unclosed,
                    };
                    flow.elided_gains.extend(gains.into_iter().map(|x| (h, x)));
                    self.gain_origins(ctx, flow, (h, &[]), &kept, span);
                }
            }
        }
        // Past a handle: an `Rc` or `Arc` cell, with the type parameter whose `owned` bound
        // would keep every such payload borrow-free where one alone does, or region storage.
        let mut rc: Option<Option<(String, Span)>> = None;
        for (cell, payload, kept) in past_handles {
            match cell {
                Ty::RRef(r, into) | Ty::Gen(r, into) => {
                    let binder = ctx.region_binder(&r).ok_or(r);
                    let binder = binder.as_ref().copied().map_err(String::as_str);
                    let at = RegionStore::Overwrite(Some(&into));
                    self.region_store(ctx, flow, binder, (&into, &kept), at, span);
                }
                _ => {
                    let owned = self.borrow_only_in_param(&payload);
                    rc = Some(match rc {
                        None => owned,
                        Some(o) => o.filter(|o| owned.as_ref() == Some(o)),
                    });
                }
            }
        }
        if let Some(owned) = rc {
            let msg = "this call may store a borrow into a `Mutex` in an `Rc` or `Arc` cell its arguments reach, past the handle: every copy of the handle reaches it, outside local storage, where its origin cannot be confined";
            let blame = (Vec::new(), Blame::new());
            self.err_owned((Rule::Store, span), msg.to_string(), blame, owned);
        }
        // Each supplied capability's lent storage.
        // Per lent storage: its capability, its nodes, and the types of its positions.
        let mut lent_storage: Vec<(usize, BTreeSet<usize>, Vec<Ty>)> = Vec::new();
        for (k, c) in caps.iter().enumerate() {
            let trait_row = (self.idx.is_trait_effect(&c.sig.effect)).then_some(&c.sig.row);
            for (decl, ty) in self.op_handouts(c) {
                let provider = match &c.results {
                    Some(m) => OpProvider::Known(m),
                    None => OpProvider::Any(trait_row),
                };
                let mut r = self.declared_result(provider, &c.sig.effect, &decl);
                if c.canon_nested {
                    r.state = false;
                    r.deps &= !self.stateless(&c.sig.effect);
                }
                // Where a store through what it hands lands, as through a local holding it, at
                // each of its `&mut` positions however deep (`&mut &mut Option<&mut &Int>`).
                let deps = ctx.op_deps(flow, c, r);
                let mut through = vec![(ty.clone(), Taken::Stored)];
                // A mutex it lends is written where only a shared loan lends it, too.
                through.extend((self.holder_positions(&ty).list.iter()).filter_map(|p| {
                    let (lent, to, taken) = match p.kind {
                        PosKind::Mut => (Mutability::Mut, p.ty.clone(), Taken::Stored),
                        PosKind::Lock if p.lent => {
                            let cell = Ty::Mutex(Box::new(p.ty.clone()));
                            (Mutability::Shared, cell, Taken::Cell)
                        }
                        _ => return None,
                    };
                    (self.carries_borrow(&p.ty))
                        .then(|| (Ty::Borrow(lent, Box::new(to), None), taken))
                }));
                let nodes: BTreeSet<usize> = (through.iter())
                    .flat_map(|(t, taken)| self.frontier(ctx, flow, (Some(t), *taken), &deps))
                    .filter(|&x| !ctx.loan_marker(x))
                    .collect();
                if !nodes.is_empty() {
                    let held = (self.holder_positions(&ty).list.iter())
                        .filter(|p| p.kind == PosKind::Mut || p.kind == PosKind::Lock && p.lent)
                        .map(|p| p.ty.clone())
                        .collect();
                    lent_storage.push((k, nodes, held));
                }
            }
        }
        if lent_storage.is_empty() {
            return;
        }
        let mut reached: BTreeSet<usize> = handed.iter().flatten().copied().collect();
        for (_, nodes, _) in &lent_storage {
            reached.extend(ctx.reach_atoms(flow, nodes));
        }
        reached.extend(owners.iter().flatten().copied());
        // A supplied capability hands its instance and, where one of its ops lends its state
        // (R-HandOut clause 3's summary), that state: the callee may store what another
        // capability hands out where this one lends, where that position's type can hold a
        // borrow of what it lends (`lent_referents`), never what it lends into itself. What
        // its fields borrow lies past any borrow of its state it lends: handed to every lent
        // position, typed there by `add_origins`.
        let own: Vec<(BTreeSet<usize>, Option<Vec<Ty>>)> = (caps.iter())
            .map(|c| match self.effect_lends(&c.sig.effect, &c.sig.args) {
                true => {
                    let deps = c.node.map(|n| flow.origins(n).iter().copied());
                    reached.extend(deps.into_iter().flatten());
                    // Of an instance whose clauses are known here, only where one lends it.
                    let own: BTreeSet<usize> = c.node.into_iter().chain(c.state).collect();
                    let refs = match self.instance_lends(ctx, flow, c).is_disjoint(&own) {
                        true => Some(Vec::new()),
                        false => self.lent_referents(c),
                    };
                    (own, refs)
                }
                false => (BTreeSet::new(), Some(Vec::new())),
            })
            .collect();
        for (k, nodes, held) in &lent_storage {
            // What that storage already reaches it gains nothing from (decision 724).
            let has = flow.reach(nodes);
            let fits = |refs: &Option<Vec<Ty>>| match refs {
                None => true,
                Some(refs) => {
                    (held.iter()).any(|h| refs.iter().any(|u| self.idx.may_borrow_into(h, u)))
                }
            };
            let others = (own.iter().enumerate())
                .filter(|(j, (_, refs))| j != k && fits(refs))
                .flat_map(|(_, (s, _))| s.iter().copied());
            // A supplied capability's instance or state reached through another's lent storage
            // or an argument is handed only as above.
            let supplied = |o: &usize| own.iter().any(|(s, _)| s.contains(o));
            let mine = &own[*k].0;
            // What clauses alone store (`clauses_store`) adds nothing to what the call hands.
            let kept: BTreeSet<usize> = match extra.is_empty() {
                true => (reached.iter().copied().filter(|o| !supplied(o)))
                    .chain(others)
                    .collect(),
                false => extra.clone(),
            };
            // Storage from outside holds a borrow of this code's own only where this code stored
            // it, so a store of one is judged where it lands though a loop's pass made it before.
            let (outside, here): (Landed, Landed) =
                (nodes.iter().map(|&x| (x, None))).partition(|&(x, _)| ctx.seam_position(x));
            for (nodes, outside) in [(outside, true), (here, false)] {
                let none = OpResult::default();
                let ours = |flow: &Flow, o: usize| {
                    ctx.left_behind(flow, std::iter::once(o), none).is_some()
                };
                let kept: BTreeSet<usize> = (kept.iter().copied())
                    .filter(|&o| !has.contains(&o) || outside && ours(flow, o))
                    .filter(|o| !mine.contains(o))
                    .collect();
                if !nodes.is_empty() && !kept.is_empty() {
                    if ctx.self_ty.is_some() {
                        let at = self.store_reach(ctx, flow, &nodes);
                        for (h, kept) in self.gains(ctx, flow, &at, &kept, None) {
                            self.glue_store(ctx, flow, h, &kept, span);
                        }
                    }
                    self.add_origins(ctx, flow, &nodes, &kept, None, span);
                }
            }
        }
    }

    /// What an argument of type `t` with origins `o` points at itself: the storage its place
    /// lies in (an `&mut`'s `lent` place too) and, for an `&mut`, the shapes that place lies
    /// in. A callee reaches these through the argument, not behind it (`points_at`).
    fn pointed(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        t: &Ty,
        o: &BTreeSet<usize>,
        lent: Option<&Option<BTreeSet<usize>>>,
    ) -> (BTreeSet<usize>, BTreeSet<usize>) {
        let mut own = self.direct_storage(ctx, flow, o);
        if let (Ty::Borrow(Mutability::Mut, ..), Some(Some(l))) = (t, lent) {
            own.extend(l.iter().copied());
        }
        // A borrow into the shapes an `&mut` argument's place lies in is a borrow of it.
        let shapes = match t {
            Ty::Borrow(Mutability::Mut, ..) => {
                (o.iter().copied()).filter(|&x| ctx.shape_node(x)).collect()
            }
            _ => BTreeSet::new(),
        };
        (own, shapes)
    }

    /// A closure literal's type, resolved where it is written: its `for<…>` binders, each its
    /// own region, innermost over its capabilities, parameters and result, then what is in
    /// scope here (R-Home clause 12). Its parameters are no region binders of its type, since
    /// nothing instantiates them at a call. An ill-formed result is `{error}`, reported once.
    pub(super) fn closure_ty(
        &mut self,
        ctx: &mut Ctx,
        rparams: &[String],
        caps: &[CapParam],
        params: &[Param],
        (ret, span): (&Ty, Span),
    ) -> FnTy {
        let rids: Vec<String> = (rparams.iter())
            .map(|r| self.fresh_region(ctx, r).name().to_string())
            .collect();
        let binders = rparams.iter().zip(&rids);
        let binders = binders.map(|(r, rid)| (r.clone(), Binding::Region(rid.clone())));
        ctx.scopes.push(binders.collect());
        self.check_cap_params_wf(caps);
        self.cap_regions_named(rparams, caps);
        self.check_declared_bounds(caps, unit::InsideSite::Callback);
        let caps = (caps.iter())
            .map(|cp| CapParam {
                region: (cp.region.as_ref()).map(|r| self.resolve_region_in(Some(ctx), r)),
                ..cp.map_effect_args(|t| self.resolve_regions(ctx, t))
            })
            .collect();
        let params = (params.iter())
            .map(|p| {
                (self.written_ty(ctx, &p.ty, p.ty_span))
                    .unwrap_or_else(|| self.resolve_regions(ctx, &p.ty))
            })
            .collect();
        let ret = self.written_ty(ctx, ret, span).unwrap_or(Ty::Error);
        ctx.scopes.pop();
        FnTy {
            rparams: rids,
            caps,
            params,
            ret,
            limit: None,
            portable: true,
        }
    }

    /// The places of the unit's state, named `state` (`self`), that `item` borrows `&mut` and a
    /// value of type `holder` may borrow into, as paths below it (a field, or one inside it),
    /// each with the borrow.
    fn state_lent(
        &self,
        ctx: &Ctx,
        item: ItemId,
        holder: &Ty,
        state: &str,
    ) -> Vec<(Vec<Step>, Span)> {
        let field = |f: &String| match (&ctx.clause, &ctx.self_ty) {
            (Some(c), _) => (c.fields.iter().find(|p| p.name == *f)).map(|p| p.ty.clone()),
            (None, Some(Ty::Named(n, _, args))) => self.idx.field_ty(n, args, f),
            _ => None,
        };
        (self.live.lent_mut(item, state).iter())
            .filter_map(|lent| {
                let fields = &lent.fields;
                let Some(t) = fields.first().and_then(field) else {
                    return Some((vec![Step::Any], lent.span));
                };
                let inline = self.idx.inline_path(&t, &fields[1..]);
                let path = if inline { &fields[..] } else { &fields[..1] };
                (self.idx.may_borrow_into(holder, &t))
                    .then(|| (below(path, lent.cut || !inline), lent.span))
            })
            .collect()
    }

    /// A closure literal's body, checked against its type `fty` (`closure_ty`); `rparams` are
    /// its `for<…>` binders as written, `fty.rparams` their identities. `moves` are the locals a
    /// `move(…)` list moves into it (outer local and entry; R-Held clause 4) of literal `lit`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_closure(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        (rparams, fty): (&[String], &FnTy),
        params: &[Param],
        (body, used): (&Block, &HashSet<&str>),
        span: Span,
        item: ItemId,
        by_value: bool,
        (lit, moves): (ExprId, &[(usize, &Moved)]),
    ) -> Rc<ClosureSig> {
        // The bindings the body's names resolve through, outermost first: those visible here,
        // which inside a body run where it is called are its literal's (`Ctx::layers`).
        let visible: Vec<(String, Binding)> = {
            let mut v: Vec<_> = ctx.bindings().cloned().collect();
            v.reverse();
            v
        };
        let at = body.id;
        let shared = (self.closure_bodies.entry(at))
            .or_insert_with(|| Rc::new(body.clone()))
            .clone();
        let site = Rc::new(ClosureSite {
            rparams: rparams.to_vec(),
            fty: fty.clone(),
            params: params.to_vec(),
            body: shared,
            visible: Rc::new(visible.iter().map(|(n, _)| n.clone()).collect()),
            names: visible.clone(),
            active: ctx.active.clone(),
        });
        // Second-class closure: captures capabilities and outer locals by reference. It binds
        // its own capability parameters at `own`, as a `with` binds its capability, so what it
        // does through them is told apart from what it does through its captures.
        let own = ctx.level;
        let mut iflow = Flow::default();
        let mut captured = Vec::new();
        // The locals the body's names denote here: a name denotes its innermost binding
        // (`ClosureSite::resolved`), so a local a later binding of its name shadows is named by
        // none.
        let named: HashSet<usize> = (ClosureSite::resolved(&visible).into_iter())
            .filter_map(|i| match &visible[i] {
                (n, Binding::Local(id)) if used.contains(n.as_str()) => Some(*id),
                _ => None,
            })
            .collect();
        let mut cap = Captures::default();
        for (n, b) in &visible {
            match b {
                // A moved capture is not the enclosing code's: it is declared below.
                Binding::Local(id) if moves.iter().any(|(m, _)| m == id) => {}
                // A variable the body never names is no capture (W-ClosureBorrow clause 5): it
                // holds nothing the body reaches, and what it borrows says nothing of where the
                // body runs, since nothing holds it until then. A child or task in scope is what
                // runs beside the body, and an owner names its region in the body's types.
                Binding::Local(id)
                    if matches!(ctx.locals[*id].kind, LocalKind::Var(_))
                        && !named.contains(id)
                        && !matches!(ctx.locals[*id].ty(), Ty::Owner(..)) => {}
                Binding::Local(id) => {
                    let owned = flow.get(*id) || self.local_is_copy(&ctx.locals[*id]);
                    // One the body names holds no value here: its use there says why, as
                    // uninitialised storage's (R-Init) or a moved value's (W-Move).
                    if owned || (!by_value && named.contains(id)) {
                        let nid = cap.take(ctx, *id, owned, &mut iflow, format_args!("`{n}`"));
                        captured.push((n.clone(), Binding::Local(nid)));
                    }
                }
                Binding::Cap(c) => {
                    // Its frame capability's nodes too: a frame hold inside reads them there.
                    for o in c.nodes() {
                        cap.take(
                            ctx,
                            o,
                            flow.get(o),
                            &mut iflow,
                            format_args!("capability `{n}`"),
                        );
                    }
                    let c = c.remap(&|o| cap.inner(o));
                    let c = Box::new(c.expect("a captured capability's nodes are taken"));
                    captured.push((n.clone(), Binding::Cap(c)));
                }
                Binding::Region(_) => captured.push((n.clone(), b.clone())),
            }
        }
        // A moved capture brings its home in only where it binds it: a region it names beside
        // that, or owns together with others (an `Arc`'s payload), is storage of the code here,
        // which the body writes as a capture's (R-Spawn clause 14).
        for &(id, m) in moves {
            let mut named = Vec::new();
            ctx.locals[id].ty().held_regions(&mut named);
            for r in named {
                let Some(b) = ctx.region_binder(&r).filter(|&b| b != id) else {
                    continue;
                };
                let what = format_args!("the owner of moved `{}`'s region", m.name);
                cap.take(ctx, b, flow.get(b), &mut iflow, what);
            }
        }
        let mut inner = cap.inner_ctx(ctx, (flow, &mut iflow), moves, by_value);
        iflow.facts = flow.facts.clone();
        iflow
            .facts
            .retain_terms(|t| matches!(t, factstate::Term::Ghost(_) | factstate::Term::Zero));
        // The ways to what they lead to (R-Loan clause 30), where they were named from, captured or
        // not: one that may lead elsewhere by the time the body runs has none (`way_behind`).
        let named = |x: usize| cap.inner(x).unwrap_or(Route::outside(x));
        iflow.routes = (flow.routes.iter())
            .filter_map(|(&l, r)| {
                let r = Route {
                    of: named(r.of),
                    at: r.at.clone(),
                    by: r.by.iter().map(|&x| named(x)).collect(),
                };
                Some((cap.inner(l)?, r))
            })
            .collect();
        // Origins of captured locals, re-indexed into the closure.
        for (nid, &id) in cap.outers() {
            iflow.set_origins(
                &inner.locals,
                nid,
                flow.origins(id)
                    .iter()
                    .map(|x| cap.inner(*x).expect("a captured node"))
                    .collect(),
            );
            if let Some(set) = flow.uninit.get(&id) {
                iflow.uninit.insert(nid, set.clone());
            }
            // One the code here may still change behind the facts' back changes so in the body.
            if flow.facts.is_unstable(factstate::Term::Local(id)) {
                iflow.facts.unsettle(factstate::Term::Local(nid));
            }
            // And where a store made it borrow a capture, which the body's reports name.
            for (&(_, o), &s) in flow.stores.range((id, 0)..=(id, usize::MAX)) {
                if let Some(o) = cap.inner(o) {
                    iflow.stores.insert((nid, o), s);
                }
            }
            // A captured holder keeps inside what a hand-out gave it outside.
            for &(_, x) in flow.elided_gains.range((id, 0)..=(id, usize::MAX)) {
                if let Some(x) = cap.inner(x) {
                    iflow.elided_gains.insert((nid, x));
                }
            }
            // A capture is read by reference where the closure runs, after code here may have
            // stored a borrow into it (a callee given `&mut` to it): what a value holding borrows
            // borrows then is not known, so one read out of it is stored into another capture
            // only if its type carries no borrow (W-ClosureBorrow). One gone holds nothing.
            let l = &inner.locals[nid];
            let holds =
                iflow.get(nid) && !matches!(l.ty(), Ty::Borrow(..)) && self.carries_borrow(l.ty());
            if matches!(l.kind, LocalKind::Var(_)) && l.captured && holds {
                iflow.add_origins(&inner.locals, nid, [nid]);
            }
        }
        // The body runs after code here may have re-pointed a borrowing capture: handed on (a
        // spawned child, a callback), it is judged once, here (W-ClosureBorrow clause 6). A
        // capture is re-pointed by a store into its own storage (`r = &mut b`, `let pr = &mut
        // r`), or by a write through a reference, or a reference handed to a call or handler, of
        // this item (`*pr = &mut b`, `f(pr)`), where storage it points to may hold a borrow: its
        // own changes by name alone. So it may hold borrows of the owned captures its
        // type may borrow into, of a parameter's referent and what `self`'s fields borrow, and
        // of their shape (`shape_of`, R-ShapeStable clause 3), through a non-unique path where
        // one reaches a shape behind a handle. Which of them a write through it lands on is its
        // frontier, by its type (`frontier`): they are alternatives. Those it may hold an `&mut`
        // of, the places this item borrows so, it holds an exclusive loan of here too, taken by
        // the time the body runs or not (`Loan::repoint`), and no fact names them.
        let owned: Vec<usize> = (0..cap.len()).filter(|&n| iflow.get(n)).collect();
        for nid in 0..cap.len() {
            let l = &inner.locals[nid];
            // A borrow of what holds none is re-pointed by a store into the capture itself: one
            // into a field (`k.a = 5`) lands past it.
            let stored = match l.ty() {
                Ty::Borrow(_, to, _) if !self.carries_borrow(to) => {
                    self.live.stored_whole(item, &l.name)
                }
                ty => self.live.stored(item, &l.name) && self.carries_borrow(ty),
            };
            let repointed =
                stored || (self.live.through(item) && self.idx.repointed_unnamed(l.ty()));
            if !(l.captured && matches!(l.kind, LocalKind::Var(_)) && repointed) {
                continue;
            }
            let targets: Vec<usize> = owned
                .iter()
                .copied()
                .filter(|&m| {
                    let t = &inner.locals[m];
                    m != nid
                        && match t.kind {
                            // No borrow of a closure leads into what it captured.
                            LocalKind::Var(_) if matches!(t.ty(), Ty::Fn(..)) => {
                                self.idx.may_point_at_code(l.ty())
                            }
                            LocalKind::Var(_) | LocalKind::SelfField { .. } => {
                                // No `&mut` leads into one that this item borrows so nowhere
                                // (clause 7): what can hold no other borrow is not given it.
                                let never = || {
                                    let of = Box::new(t.ty().clone());
                                    matches!(t.kind, LocalKind::Var(_))
                                        && self.live.lent_mut(item, &t.name).is_empty()
                                        && self.idx.borrows_unlike(
                                            &Ty::Borrow(Mutability::Shared, of, None),
                                            l.ty(),
                                        )
                                };
                                self.idx.may_borrow_into(l.ty(), t.ty()) && !never()
                            }
                            LocalKind::Referent => true,
                            LocalKind::SelfState => {
                                !self.state_lent(ctx, item, l.ty(), &t.name).is_empty()
                            }
                            LocalKind::Pending
                            | LocalKind::Instance
                            | LocalKind::State
                            | LocalKind::Frame
                            | LocalKind::Generation
                            | LocalKind::Variant
                            | LocalKind::Replaced
                            | LocalKind::Element
                            | LocalKind::Shared
                            | LocalKind::Loan
                            | LocalKind::Holder
                            | LocalKind::Home
                            | LocalKind::Lent
                            | LocalKind::Child => false,
                        }
                })
                .collect();
            // A `fn` value, an owner or a `Slots` table points at no place
            // (`repoints_to_place`).
            let shaped: &[usize] = if self.idx.repoints_to_place(l.ty(), false) {
                &targets
            } else {
                &[]
            };
            let through_shared = self.idx.repoints_to_place(l.ty(), true)
                && (targets.iter()).any(|&m| self.idx.shape_behind_handle(inner.locals[m].ty()));
            let shapes = self.shape_of(&mut inner, shaped.iter().copied(), through_shared);
            // They are the nodes of storage outside the closure, as its captures are.
            for &s in &shapes {
                inner.locals[s].captured = true;
            }
            let mut given: Vec<(usize, Vec<Step>, Span)> = Vec::new();
            if self.has_mut_borrow(inner.locals[nid].ty()) {
                for &m in &targets {
                    let t = &inner.locals[m];
                    match t.kind {
                        // A received `&mut` lends its storage under its own name and that of
                        // each copy of it, so all of it stands for a place there; but where the
                        // item spells each way in, those it borrows of it: below `x`, an `&mut`
                        // parameter it never re-points nor reads whole.
                        LocalKind::Referent => {
                            let x = t.name.trim_start_matches('*');
                            let lent = self.live.lent_mut(item, x);
                            let spelled = t.name == x
                                && !self.live.stored(item, x)
                                && !self.live.read_bare(item, x);
                            match t.ty() {
                                Ty::Borrow(Mutability::Shared, ..) => {}
                                Ty::Borrow(_, to, _) if spelled => {
                                    for lent in lent {
                                        let (f, cut) = (lent.behind.as_ref())
                                            .map_or((&lent.fields, lent.cut), |(f, cut)| (f, *cut));
                                        let inline = !f.is_empty() && self.idx.inline_path(to, f);
                                        let f = if inline { &f[..] } else { &[] };
                                        given.push((m, below(f, cut || !inline), lent.span));
                                    }
                                }
                                _ => {
                                    let at = lent.first().map_or(span, |l| l.span);
                                    given.push((m, below(&[], true), at));
                                }
                            }
                        }
                        LocalKind::Var(_) => {
                            for lent in self.live.lent_mut(item, &t.name) {
                                // One below a borrow or a handle lies in other storage: all of
                                // `m` stands for it.
                                let inline = self.idx.inline_path(t.ty(), &lent.fields);
                                let fields = if inline { &lent.fields[..] } else { &[] };
                                given.push((m, below(fields, lent.cut || !inline), lent.span));
                            }
                        }
                        LocalKind::SelfState => {
                            let holder = inner.locals[nid].ty();
                            let lent = self.state_lent(ctx, item, holder, &t.name);
                            given.extend(lent.into_iter().map(|(path, at)| (m, path, at)));
                        }
                        // A field of its own node, in `finally` or drop glue.
                        _ => given.push((m, below(&[], true), span)),
                    }
                }
            }
            let holder = inner.locals[nid].label();
            let mut loans = Vec::with_capacity(given.len());
            for (nth, (m, path, at)) in given.into_iter().enumerate() {
                iflow.facts.unsettle(factstate::Term::Local(m));
                loans.push(inner.repoint_loan((nid, nth), (m, path), &holder, at));
            }
            let to = targets.into_iter().chain(shapes).chain(loans);
            iflow.add_origins(&inner.locals, nid, to);
        }
        // A captured capability whose `with` is in the enclosing code outlives none of that
        // code's storage bound inside the `with`, and is inside the rest: what the literal
        // captures that is bound at or outside the `with` (a loan or variant node stands for
        // storage reached beside it), as a borrow argument's is (R-Bound clause 21). A task
        // the body hands over through it may hold that until the `with`'s `finally` (R-Held
        // clause 10); the enclosing code holds it from the literal on (`ClosureSig::held`).
        // A `dyn` box's body is not the enclosing code's.
        if !by_value {
            for (_, b) in &mut captured {
                let Binding::Cap(c) = b else { continue };
                if !ctx.withs.contains(&c.level) {
                    continue;
                }
                let outside = cap
                    .outers()
                    .filter(|&(_, &o)| {
                        let l = &ctx.locals[o];
                        matches!(l.kind, LocalKind::Loan | LocalKind::Variant) || l.level <= c.level
                    })
                    .map(|(n, _)| n);
                let mut inside = (*c.inside).clone();
                inside.extend(outside);
                c.inside = Rc::new(inside);
            }
        }
        inner.scopes.push(captured.into());
        let binders = (rparams.iter().zip(&fty.rparams))
            .map(|(r, rid)| (r.clone(), Binding::Region(rid.clone())))
            .collect();
        inner.scopes.push(binders);
        let mut cap_param_uids = Vec::new();
        if !fty.caps.is_empty() {
            let cbounds = self.start_bounds(&fty.caps, None, false);
            let mut cscope = Vec::new();
            for (cp, b) in fty.caps.iter().zip(&cbounds) {
                let mut sig = b.assumed().clone();
                match &cp.region {
                    Some(r) => sig.region = Some(r.clone()),
                    None if sig.region.as_deref() == Some(AMBIENT) => {
                        sig.region = Some(self.ambient_id());
                    }
                    None => {}
                }
                let uid = self.uid();
                cap_param_uids.push(uid);
                inner.seats.insert(uid, Seat::Literal(inner.level));
                let (n, s) = self.bind_cap(&mut inner, &mut iflow, (&cp.name, &sig), None);
                let mut info = CapInfo::new(sig, own, uid);
                info.node = Some(n);
                info.state = Some(s);
                // A capability parameter's holder positions are the seam's, storage outside the
                // literal as a captured capability's state is (W-ClosureBorrow clause 5, R-Dyn
                // clause 4): its caller lands nothing there (R-Store clause 8).
                if self.cap_holds(&info) {
                    inner.locals[s].captured = true;
                }
                cscope.push((cp.name.clone(), Binding::Cap(Box::new(info))));
            }
            // What each bound has it inside, here: another of these capabilities, and the
            // literal's captures, bound outside it (R-Held clause 10).
            let nodes: Vec<(usize, usize)> = (cscope.iter())
                .filter_map(|(_, b)| match b {
                    Binding::Cap(c) => Some((c.node?, c.state?)),
                    _ => None,
                })
                .collect();
            for (i, b) in cbounds.iter().enumerate() {
                let mut named = BTreeSet::new();
                for x in b.inside() {
                    match x {
                        Inside::Captures => named.extend(0..cap.len()),
                        Inside::Name(n) => {
                            if let Some(j) = fty.caps.iter().position(|c| c.name == *n) {
                                named.extend([nodes[j].0, nodes[j].1]);
                            }
                        }
                    }
                }
                if let (false, Binding::Cap(c)) = (named.is_empty(), &mut cscope[i].1) {
                    c.inside = Rc::new(named);
                }
            }
            inner.scopes.push(cscope.into());
        }
        inner.scopes.push(Scope::default());
        // A moved capture is a local of the task frame, owned by the body, which must consume
        // it (R-Held clause 4); it holds what its value borrows outside. A moved closure's
        // literal names the captured copies, as a captured one's does (decision 6863).
        let mut moved = Vec::new();
        for &(id, m) in moves {
            let ty = ctx.locals[id].ty().clone();
            let closure =
                (ctx.locals[id].closure.as_deref()).map(|c| Rc::new(c.remap(&|x| cap.inner(x))));
            let nid = self.declare(&mut inner, &mut iflow, &m.name, ty, closure, m.span);
            self.bind_home(&mut inner, nid);
            let o = (flow.origins(id).iter())
                .filter_map(|x| cap.inner(*x))
                .collect();
            iflow.set_origins(&inner.locals, nid, o);
            moved.push((nid, m));
        }
        let start = self.task_start(&mut inner, &iflow, &moved, lit);
        let mut param_ids = BTreeSet::new();
        let mut referents = Vec::new();
        let mut received = Vec::with_capacity(params.len());
        for (i, p) in params.iter().enumerate() {
            if params[..i].iter().any(|q| q.name == p.name) {
                let msg = format!("closure parameter `{}` is declared twice", p.name);
                self.err(Rule::Name, p.span, msg);
            }
            // A closure's parameters are not callback parameters: nothing instantiates their
            // envelopes, so a closure cannot take a callback (W-FnValue).
            if let Ty::Fn(..) = p.ty {
                let n = &p.name;
                let msg =
                    format!("closure parameter `{n}` is a fn value; closures take no callbacks");
                self.err(Rule::FnValue, span, msg);
            }
            let pty = fty.params[i].clone();
            let region = binds_region(&pty).then(|| self.fresh_region(&inner, &p.name));
            let first = inner.locals.len();
            let (id, r) =
                self.declare_param(&mut inner, &mut iflow, (&p.name, region), pty, p.span);
            received.push((id, r, p.span));
            param_ids.insert(id);
            // A parameter's referent is the caller's storage, outside the closure like a capture.
            for r in first..inner.locals.len() {
                inner.locals[r].captured = r != id;
            }
            referents.push(first + 1..inner.locals.len());
            (inner.handed).extend((first + 1..inner.locals.len()).map(|r| (r, own)));
        }
        let ret = &fty.ret;
        inner.ret_ty = Some(ret.clone());
        inner.body_scope = inner.scopes.len();
        // Borrows leave a closure called by name where its body runs at the call; one handed
        // on must have none to leave by (W-ClosureBorrow clause 6): its stores outside it are
        // counted for that.
        inner.closure_stores = Some(std::cell::Cell::new(0));
        // What it writes through each `&mut` it captures is gathered as a function's of its
        // parameters.
        inner.param_foots = (0..cap.len())
            .filter(|&n| {
                inner.locals[n].captured && matches!(inner.locals[n].kind, LocalKind::Var(_))
            })
            .filter_map(|n| self.param_foot(&inner, &iflow, (usize::MAX, n)))
            .collect();
        let body_info = self.check_block_typed(&mut inner, &mut iflow, body, Some(ret));
        let (mut ty, mut eff, mut origins) = (body_info.ty, body_info.eff, body_info.origins);
        // A cancellation before the body runs its start guards (R-Held clause 9).
        eff.join(start);
        let tail_at = body.tail.as_ref().map_or(body.end, |t| t.span);
        // A borrow into the shape of captured storage is tied at each call to that storage's
        // variant node in the enclosing code (the summary's `Shape`), whose writes retire it.
        // So is one into what an argument points to: a call by name runs the body on it, and
        // handed on the borrow is W-ClosureBorrow's (`borrows_out`).
        let tied: BTreeSet<usize> = (inner.nodes.variants.iter())
            .filter(|(s, _)| **s < cap.len() || referents.iter().any(|r| r.contains(s)))
            .map(|(_, v)| *v)
            .collect();
        self.expect_ty(ret, &ty, span);
        self.result_loans(&inner, &iflow, (&ty, &origins), "the closure", tail_at);
        if let Some((rf, vals)) = iflow.exits.remove(&(OUTER, false)) {
            self.release_at_returns(&mut inner, &rf, &vals);
            for v in vals {
                ty = join_ty(&ty, &v.ty).unwrap_or(ty);
                origins.extend(v.origins.iter().copied());
                self.result_loans(&inner, &rf, (&v.ty, &v.origins), "the closure", v.val_span);
                self.result_escape(
                    &inner,
                    &iflow,
                    &param_ids,
                    &v.origins,
                    &[(ret, span), (&v.ty, v.val_span)],
                    v.val_span,
                    "the closure",
                    &tied,
                );
            }
            self.absorb(&mut inner, &mut iflow, rf, span);
        }
        self.result_escape(
            &inner,
            &iflow,
            &param_ids,
            &origins,
            &[(ret, span), (&ty, tail_at)],
            tail_at,
            "the closure",
            &tied,
        );
        // Its exit (`leave_unit`), on its return and each abort that leaves it: a loan its own
        // write ended in what it received, reported where it is handed on.
        let exits: Vec<(&Flow, Fact)> = std::iter::once((&iflow, fixed()))
            .chain((iflow.aborted.range(..inner.level)).map(|(_, f)| (f, held(&f.abort_why))))
            .collect();
        let left: Vec<(usize, &entry::Received, Span)> =
            received.iter().map(|(id, r, at)| (*id, r, *at)).collect();
        let ended = (self.leave_unit(&inner, &exits, entry::Leave::Closure, &left)).handed;
        // What it leaves ended in a capture its body names (`ClosureSig::captures_ended`): a
        // loan ended before the literal has its dead generation among the captured nodes.
        let mut named_captures = (inner.scopes[0].iter())
            .filter(|(n, _)| used.contains(n.as_str()))
            .filter_map(|(n, b)| match b {
                Binding::Local(id) => Some((n, *id)),
                _ => None,
            });
        let captures_ended = named_captures.find_map(|(n, id)| {
            let own = BTreeSet::from([id]);
            let l = (exits.iter()).find_map(|(st, _)| {
                let here = st.reach(&own).into_iter().filter(|&o| o >= cap.len());
                here.filter_map(|o| inner.ended_loan(o)).next()
            })?;
            let who = format!("`{n}`, which this closure captures,");
            let (msg, notes) = inner.ended_loan_report((&who, None), l);
            let key = inner.loan_key(l);
            Some(Rc::new(EndedAtExit {
                span,
                msg,
                notes,
                key,
            }))
        });
        eff.join(self.end_scope(&mut inner, &mut iflow, (Point::End(body.id), body.end)));
        // Its capability parameters are supplied where it runs, which takes what it does through
        // them: a call by name runs the body there, and code it is handed to takes the edges and
        // atoms of what it supplies (R-Call).
        eff = eff.without_level(own);
        for &u in &cap_param_uids {
            eff.caps.remove(&u);
            eff.enters.remove(&u);
            eff.takes.retain(|t| t.cap != u);
            eff.settle(u);
        }
        eff.unmove_through(&cap_param_uids);
        // An unseen backing the body runs on what it captures runs wherever the closure runs (a
        // call, a perform or a child's start it is handed to): its stand-in names what that
        // reaches here. One of its own parameters' owners is the backing its caller hands it,
        // that caller's to enter (R-Owner clause 9).
        let inner_unseen = std::mem::take(&mut *inner.nodes.unseen.borrow_mut());
        let outer_back = |me: &mut Self, ctx: &Ctx, b: usize| match inner_unseen.get(&b) {
            None => Some(b),
            Some(s) => {
                let outer: BTreeSet<usize> =
                    (s.nodes.iter()).filter_map(|&n| cap.outer(n)).collect();
                (!outer.is_empty()).then(|| me.stand_in(ctx, outer, false))
            }
        };
        eff.backs = (std::mem::take(&mut eff.backs).into_iter())
            .filter_map(|b| outer_back(self, ctx, b))
            .collect();
        for (nid, &id) in cap.outers() {
            if matches!(
                inner.locals[nid].ty(),
                Ty::Owner(RegionClass::Tracked | RegionClass::Pool, ..)
            ) {
                ctx.locals[id].set_ty(inner.locals[nid].ty().clone());
            }
        }
        let (mut captured_locals, mut opaque) = (Vec::new(), Vec::new());
        // Inside, a written capture is its copy: the summary names the enclosing code's local.
        let outer = |w: &CapWrite| w.renamed(&|n| cap.outer(n));
        let mut writes: BTreeSet<CapWrite> = inner.cap_writes.iter().filter_map(outer).collect();
        let mut puts = inner.region_writes.clone();
        // The closure may run wherever it goes: its region writes are this code's too.
        ctx.region_writes
            .extend(inner.region_writes.iter().cloned());
        // As are its raw writes, which may be element storage behind this code's `&mut`
        // parameters (R-Footprint clause 6).
        if inner.raw_writes {
            self.note_raw_write(ctx);
        }
        ctx.unsafe_code = ctx.unsafe_code.or(inner.unsafe_code);
        ctx.unsafe_store = ctx.unsafe_store.or(inner.unsafe_store);
        // So is what it does to values of this code's type parameters: destroy them
        // (R-TypeBound clause 9), or hand them to code with its own pool.
        let destroys = inner.destroyed_tparams.clone();
        (ctx.destroyed_tparams).extend(std::mem::take(&mut inner.destroyed_tparams));
        meet_pools(ctx.destroy_pools.get_mut(), inner.destroy_pools.take());
        // What it writes through its captures it writes wherever it runs or is handed; what it
        // writes through its parameters (in regions their types name) lands in what each call
        // hands it, and that call is charged with it, a generic callee's in the storage behind
        // the type parameter it sees there (R-Spawn clauses 12 and 13).
        let mut captured_puts = BTreeSet::new();
        let mut read_only = BTreeSet::new();
        for (n, b) in inner.scopes[0]
            .iter()
            .filter(|(n, _)| used.contains(n.as_str()))
        {
            let Binding::Local(id) = b else { continue };
            let l = &inner.locals[*id];
            captured_locals.push((n.clone(), l.ty().clone()));
            let foot = inner.param_foots.iter().find(|pf| pf.local == *id);
            if foot.is_some_and(|pf| !pf.moves && pf.foot == *Footprint::NONE) {
                read_only.extend(cap.outer(*id));
            }
            match &l.closure {
                // A captured closure brings its own captures, already transitive.
                Some(c) => {
                    captured_locals.extend(c.captured.iter().cloned());
                    opaque.extend(c.opaque.iter().cloned());
                    writes.extend(c.writes.iter().filter_map(outer));
                    puts.extend(c.puts.iter().cloned());
                    captured_puts.extend(c.captured_puts.iter().cloned());
                }
                // A local bound to a callback parameter stands for it (W-FnValue clause 1).
                None if matches!(l.ty(), Ty::Fn(..)) && !l.portable_cb => opaque.push(
                    (l.callback.clone())
                        .filter(|g| inner.callbacks.contains_key(g))
                        .unwrap_or_else(|| n.clone()),
                ),
                None => {}
            }
        }
        // A moved capture goes wherever the task goes (R-Held clause 6, R-Spawn).
        captured_locals.extend(
            (moved.iter()).map(|&(nid, m)| (m.name.clone(), inner.locals[nid].ty().clone())),
        );
        let mut param_regions = BTreeSet::new();
        for t in &fty.params {
            self.idx.ref_regions(t, &mut param_regions);
        }
        captured_puts.extend(
            (puts.iter())
                .filter(|r| !matches!(r, Storage::Region(g) if param_regions.contains(g)))
                .cloned(),
        );
        let cap_sigs = inner.scopes[0]
            .iter()
            .filter_map(|(n, b)| match b {
                Binding::Cap(c) if eff.caps.contains(&c.uid) => Some((
                    n.clone(),
                    c.sig.clone(),
                    c.cause(Narrowing::Attr(BoundAttr::Portable)),
                )),
                _ => None,
            })
            .collect();
        let cap_tokens = (inner.scopes[0].iter())
            .filter_map(|(n, b)| match b {
                Binding::Cap(c) if eff.caps.contains(&c.uid) => Some((n, c)),
                _ => None,
            })
            .flat_map(|(n, c)| {
                let given = (ctx.scope_caps())
                    .filter(|(_, g)| c.reach.contains_key(&g.uid))
                    .map(|(n, g)| (n.to_string(), g));
                std::iter::once((n.clone(), &**c)).chain(given)
            })
            .map(|(name, c)| CapToken {
                name,
                uid: c.uid,
                level: c.level,
                sig: c.sig.clone(),
            })
            .collect();
        // A token it captures without naming it may have been left behind (R-Migrate).
        let outer_used_caps: BTreeSet<usize> = eff.caps.iter().copied().collect();
        self.stale_use(ctx, flow, outer_used_caps, span, "this closure");
        // What the body holds across a callback call is in the enclosing code's locals, except
        // the referents of the closure's own parameters: those count as held across a migration
        // point, for the closure's call sites to check (R-Migrate).
        let n_cap = cap.len();
        let moves_params = inner.held_params(&referents);
        let mut pins = BTreeMap::new();
        for (g, pin) in &inner.pins {
            inner.mark_migrated(pin.nodes.iter().copied().filter(|&n| n >= n_cap), &fixed());
            let nodes = (pin.nodes.iter()).filter_map(|&n| cap.outer(n));
            let outer = Pin {
                why: pin.why.clone(),
                nodes: nodes.collect(),
                ..pin.clone()
            };
            pins.insert(g.clone(), outer);
        }
        // What the body did with the enclosing code's storage it does where the closure is
        // called: what it holds across its own migration points moves then (a parameter's
        // referent among it is that code's caller's to check, as if held there: R-Migrate,
        // `holds_params`), and an owner whose backing it enters enters it there
        // (`enters_backings`). A boxed closure's captures are its own portable copies, which
        // move with the task (R-Dyn clause 3).
        let mut own_backs = VecSet::new();
        let mut marks = ctx.nodes.marks.borrow_mut();
        for (&n, m) in inner.nodes.marks.borrow().iter() {
            let Some(o) = cap.outer(n) else {
                continue;
            };
            let mut m = m.clone();
            if by_value {
                m.held = None;
            }
            // A loan of its own capability parameter there is of what its holder supplies.
            let loans = std::mem::take(&mut m.backed_loans);
            let (own, loans): (Vec<_>, Vec<_>) =
                (loans.into_iter()).partition(|(u, _)| cap_param_uids.contains(u));
            own_backs.extend(own.into_iter().map(|(u, h)| (u, h, o)));
            m.backed_loans = loans.into_iter().collect();
            if m != Marks::default() {
                marks.entry(o).or_default().join(&m);
            }
        }
        drop(marks);
        let mut own_given = VecSet::new();
        eff.given = (std::mem::take(&mut eff.given).into_iter())
            .filter_map(|(g, i, u)| match u.filter(|u| cap_param_uids.contains(u)) {
                Some(u) => {
                    own_given.insert((g, i, u));
                    None
                }
                None => Some((g, i, u)),
            })
            .collect();
        // Whether a borrow leaves the body other than where it runs: a store into storage outside
        // it, or a result that borrows storage of the enclosing code (a capture, an argument's
        // referent, a loan of one or the shape of one).
        debug_assert!(
            iflow.unwinding.is_empty(),
            "an abort path stopped past its `with`"
        );
        let stores = (inner.closure_stores.take()).map_or(0, std::cell::Cell::into_inner);
        // A result with origins may hold storage of the code it is written in (one of the
        // body's own is R-Escape at its exit).
        let borrows_out = stores > 0 || !origins.is_empty();
        let holds_params = inner.held_params(&referents);
        let param_backs = (inner.marks_of(referents.iter().cloned().flatten())).backed_loans;
        let own_caps = (inner.scoped_caps())
            .filter(|(_, c)| cap_param_uids.contains(&c.uid))
            .filter_map(|(_, c)| Some((c.uid, c.state?)));
        eff.loans.caps.union(inner.lent_loans(own_caps));
        Rc::new(ClosureSig {
            eff,
            captured: captured_locals,
            self_fields: super::walk::self_fields_named(body),
            cap_sigs,
            cap_tokens,
            opaque,
            callbacks: inner.callbacks,
            pins,
            writes,
            read_only,
            puts,
            captured_puts,
            holds_params,
            moves_params,
            cap_param_uids,
            param_backs,
            own_backs,
            own_given,
            borrows_out,
            keeps_shapes: !inner.locals[..cap.len()].iter().any(|l| l.shape_lost.get()),
            ended,
            captures_ended,
            // A moved closure value still points to the environment its literal built where
            // its local is, so the task depends on that local, as on a copied one (R-Held
            // clause 4).
            moved: (moves.iter())
                .map(|&(id, _)| {
                    let l = &ctx.locals[id];
                    let mut o = flow.origins(id).clone();
                    if (l.closure.as_ref()).is_some_and(|c| c.reads_environment()) {
                        o.insert(id);
                    }
                    (o, l.ty().clone())
                })
                .collect(),
            held: (inner.held_out.take().into_iter().flatten())
                .map(|h| h.renamed(&|n| cap.outer(n)))
                .collect(),
            destroys,
            site,
        })
    }

    /// R-Escape at a function or closure exit: the result may not borrow a parameter's own
    /// storage, nor name a region a parameter owns; both end with the call. `tys` are the
    /// declared and actual result types, each with where it is written; `tail` is the result.
    /// Nor, by R-ShapeStable, borrow into an enum payload or through a non-unique path.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn result_escape(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        params: &BTreeSet<usize>,
        origins: &BTreeSet<usize>,
        tys: &[(&Ty, Span)],
        tail: Span,
        what: &str,
        tied: &BTreeSet<usize>,
    ) {
        let origins = &(origins | &self.home_gains(ctx, flow, tys[0].0));
        let mut reached = flow.reach(origins);
        reached.retain(|n| !tied.contains(n));
        // A result declared to borrow from parameter `v` may borrow into the shape of what `v`
        // reaches through its borrows: each caller ties it to its own node of that shape
        // (R-ShapeStable clauses 6–7).
        if let Some(declared) = tys[0].0.declared_origins() {
            for root in declared.iter().filter_map(|p| p.path.first()) {
                if let Some(&Binding::Local(p)) = ctx.lookup(root) {
                    for v in ctx.reach_shapes(flow, flow.origins(p)) {
                        reached.remove(&v);
                    }
                }
            }
        }
        let label = format!("the result of {what}");
        self.shape_exit(ctx, (tys[0].0, Leaving::Value), &reached, &label, tail);
        // A range lent from a by-value parameter's storage ends with it (R-Disjoint clause 1).
        let held = ctx.through_held(flow, origins);
        if let Some(&id) = held.iter().find(|o| params.contains(o)) {
            let x = ctx.locals[id].label();
            let msg = format!("{label} borrows parameter `{x}`, which ends with the call");
            self.err(Rule::Escape, tail, msg);
        }
        self.owner_region_escape(ctx, params, tys, &label);
    }

    /// R-Loan at a function or closure exit: the result, of type `ty` holding `origins`
    /// produced at `at`, may hold no loan a write ended after it was made (a `with`'s exit code
    /// that wrote what it lends, R-Loan clause 15, decision 6580): the caller would read it
    /// after that write. Each exit value is checked where it leaves, the tail with its own
    /// origins. A result whose type holds a borrow only inside a parameter's values holds the
    /// loan there (`Some(val)` of `pop`).
    pub(super) fn result_loans(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (ty, origins): (&Ty, &BTreeSet<usize>),
        what: &str,
        at: Span,
    ) {
        if let Some(o) = ctx.lost_loan(flow, origins) {
            let who = format!("the result of {what}");
            let owned = self.borrow_only_in_param(ty);
            self.report_ended_loan(ctx, (&who, None), o, at, owned);
        }
    }

    /// R-Escape where the scopes of `owners` end with a value leaving them (a function, closure
    /// or clause result, an `abort` value): its types `tys` may not name a region one of them
    /// owns, which ends there. One that owns the home a parameter's type names takes it along,
    /// under the name the signature gives it. Returns whether one does.
    pub(super) fn owner_region_escape(
        &mut self,
        ctx: &Ctx,
        owners: &BTreeSet<usize>,
        tys: &[(&Ty, Span)],
        what: &str,
    ) -> bool {
        let mut escaped = false;
        for &id in owners {
            // A parameter borrowing an owner names its argument's region, which outlives it.
            let Some(r) = (ctx.locals[id].region.as_ref())
                .filter(|_| !matches!(ctx.locals[id].ty(), Ty::Borrow(..)))
            else {
                continue;
            };
            let owner = matches!(ctx.locals[id].ty(), Ty::Owner(..));
            let named = tys.iter().find(|(t, _)| {
                let mut regions = Vec::new();
                t.held_regions(&mut regions);
                (regions.iter()).any(|x| r.is(x) && (owner || !self.idx.owns_region(t, x)))
            });
            if let Some(&(_, at)) = named {
                let x = &ctx.locals[id].label();
                let msg = format!(
                    "{what} names region `{r}`, which `{x}` owns and releases when its scope ends"
                );
                self.err(Rule::Escape, at, msg);
                escaped = true;
            }
        }
        escaped
    }

    /// `rule` at a function or clause exit when the return type declares `&{…} T`: the result's
    /// origins must be confined to the referents of the parameters the declaration names and the
    /// nodes `also` admits: for a tail-like clause's value or a `resume` of the clause's own
    /// continuation, the perform site's frame those referents depend on (R-HandOut clause 2), and
    /// in a clause the handler instance's, which `declared_result` judges. A function's result is
    /// R-Escape's (clause 12), a clause's or `resume` value's R-HandOut's. Returns the variant
    /// nodes of the storage it refuses: that a borrow of it may point into its shape is no second
    /// fault (R-ShapeStable clause 6), so `shape_exit` is given the rest.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_declared_ret_origins(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        ret_ty: &Ty,
        param_refs: &BTreeMap<String, usize>,
        also: impl IntoIterator<Item = usize>,
        origins: &BTreeSet<usize>,
        span: Span,
        what: &str,
        rule: Rule,
    ) -> BTreeSet<usize> {
        let Some(declared) = ret_ty.declared_origins() else {
            return BTreeSet::new();
        };
        let roots: Vec<(usize, bool)> = (declared.iter())
            .filter_map(|path| Some((*param_refs.get(path.path.first()?)?, path.range.is_some())))
            .collect();
        let mut allowed: BTreeSet<usize> = roots.iter().map(|&(r, _)| r).chain(also).collect();
        // What a named referent borrows outlives it too: a borrow read out of it may be held.
        let behind: Vec<usize> = (allowed.iter())
            .flat_map(|&r| flow.reach(flow.origins(r)))
            .filter(|o| ctx.referents.contains(o) && ctx.locals[*o].kind == LocalKind::Referent)
            .collect();
        // A referent named only with a range is borrowed only through the elements it lends,
        // never whole: each caller lends just that range again (R-Disjoint clause 4).
        for &(r, _) in &roots {
            if roots.iter().all(|&(q, ranged)| q != r || ranged) {
                allowed.remove(&r);
            }
        }
        allowed.extend(behind);
        let reached = flow.reach(origins);
        // Elements `e` of storage `of` the result may borrow whole, or of a declared referent
        // inside the declared range (R-Disjoint): each caller lends that range again.
        let lent_from = |e: &factstate::ElementRange, of: usize| {
            allowed.contains(&of)
                || declared.iter().any(|path| {
                    if path.path.first().and_then(|root| param_refs.get(root)) != Some(&of) {
                        return false;
                    }
                    let Some((lo, hi)) = &path.range else {
                        return false;
                    };
                    let (Some(lo), Some(hi)) = (self.local_term(ctx, lo), self.local_term(ctx, hi))
                    else {
                        return false;
                    };
                    // In the fields the path names, where its callers take it to lie.
                    let within = self.fields_within(ctx.locals[of].ty(), &path.path[1..]);
                    if !within.is_empty() {
                        let mut at = e.at.iter().filter(|s| s.base.contains(&of)).peekable();
                        if at.peek().is_none() || !at.all(|s| s.path.starts_with(&within)) {
                            return false;
                        }
                    }
                    let f = self.facts_with_ranges(ctx, flow, &[lo, hi, e.lo, e.hi]);
                    f.entails(lo, e.lo, 0) && f.entails(e.hi, hi, 0)
                })
        };
        // A range may be of any of the views and storages it lends from, so each must do, but
        // for what another of them holds: those that do not are dropped, and their ranges then.
        let mut elements: BTreeSet<usize> = (reached.iter().copied())
            .filter(|&o| ctx.is_element(o))
            .collect();
        loop {
            let lent_ok = |&o: &usize| {
                let e = &ctx.nodes.elements[&o];
                let (good, rest): (Vec<usize>, Vec<usize>) = (e.of.iter().copied())
                    .filter(|&p| !ctx.loan_marker(p) && !ctx.shape_node(p))
                    .partition(|&p| elements.contains(&p) || lent_from(e, p));
                !good.is_empty()
                    && (rest.is_empty() || {
                        let held: BTreeSet<usize> = (good.iter())
                            .filter(|&&p| !ctx.is_element(p))
                            .flat_map(|&p| flow.reach(flow.origins(p)))
                            .collect();
                        rest.iter().all(|p| held.contains(p))
                    })
            };
            let kept: BTreeSet<usize> = elements.iter().copied().filter(lent_ok).collect();
            if kept.len() == elements.len() {
                break;
            }
            elements = kept;
        }
        let behind: BTreeSet<usize> = (elements.iter())
            .flat_map(|e| flow.reach(flow.origins(*e)))
            .collect();
        let refused: Vec<usize> = (reached.iter().copied())
            .filter(|&o| {
                !allowed.contains(&o)
                    && !ctx.shape_node(o)
                    && !elements.contains(&o)
                    && !behind.contains(&o)
                    && !ctx.loan_marker(o)
            })
            .collect();
        if let Some(&bad) = refused.first() {
            let x = ctx.locals[bad].label();
            let decl_str = declared
                .iter()
                .map(|p| p.to_string())
                .collect::<Vec<_>>()
                .join(", ");
            let msg = if declared.is_empty() {
                format!(
                    "the result of {what} declares `&{{}}` (borrows nothing), but it may borrow `{x}`"
                )
            } else {
                format!(
                    "the result of {what} declares origin `{{{decl_str}}}`, but it may borrow `{x}`"
                )
            };
            self.err(rule, span, msg);
        }
        (refused.iter())
            .filter_map(|o| ctx.nodes.variants.get(o).copied())
            .collect()
    }

    /// Evaluates declared origin path `path` (`v`, or `v.f…`) at a call site, given the
    /// argument `arg` passed for `v`, of type `arg_ty`, and its evaluated origins `arg_origins`:
    /// everything those reach now, the borrow's own loan and the storage it lends included,
    /// since the callee reads through what `arg` borrows as it is at the call (R-Escape clause
    /// 1), and only the path's root is held to in the callee's body. Of a field of `v` where
    /// `held` says the result can point at none of that storage itself, only what the place
    /// `arg` borrows (or is) holds now (`read_origins`, which only the place's root decides):
    /// nothing, of one that views a constant. `apart` asks so too of a range whose elements lend
    /// apart, where that is something. Either way, what the binder of each region `arg_ty` names
    /// gained, which every copy of a handle into that region reaches through its type (R-Store
    /// clause 3).
    fn eval_sig_origin_path(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        path: &OriginPath,
        (arg, arg_ty): (&Expr, Option<&Ty>),
        (arg_origins, held, apart): (&BTreeSet<usize>, bool, bool),
    ) -> BTreeSet<usize> {
        let base = match &arg.kind {
            ExprKind::Borrow(_, inner) => &**inner,
            _ => arg,
        };
        let read = ((held || apart) && path.path.len() > 1 && base.is_place())
            .then(|| self.read_origins(ctx, flow, base))
            .filter(|o| held || !o.is_empty());
        let mut out = read.unwrap_or_else(|| ctx.reach_atoms(flow, arg_origins));
        for binder in arg_ty
            .map(|t| self.region_owners(ctx, flow, t))
            .unwrap_or_default()
        {
            out.extend(flow.reach(flow.origins(binder)));
        }
        out
    }

    /// Whether a result of type `ret` points at no storage a parameter of type `param` lends, by
    /// their types: at most at what that storage holds shared borrows of (`eval_sig_origin_path`).
    /// What an `&mut` held there points to is lent through the parameter's borrow, as a reborrow
    /// is (R-Loan clause 14), so a write through that `&mut` ends it. A foreign pointer leads to
    /// anything (`Index::holds_foreign`): one there, or in the field the origin `path` declares.
    fn lends_held_only(&self, ret: &Ty, param: Option<&Ty>, path: Option<&OriginPath>) -> bool {
        let lent = match param {
            Some(Ty::Borrow(_, lent, _)) => lent,
            Some(_) => return true,
            None => return false,
        };
        let field = match (path.map(|p| &p.path[..]), &**lent) {
            (Some([_, x, ..]), Ty::Named(n, _, args)) => self.idx.field_ty(n, args, x),
            _ => None,
        };
        let there = self.lent_through(lent);
        let named = field.map(|t| self.lent_through(&t));
        !(there.iter().any(|t| self.idx.may_borrow_into(ret, t))
            || (named.as_ref().unwrap_or(&there).iter()).any(|t| self.idx.holds_foreign(t)))
    }

    /// The type `lent` of storage a borrow lends, and those of what the `&mut`s held there lead
    /// to, which is lent with it.
    fn lent_through(&self, lent: &Ty) -> Vec<Ty> {
        let mut seen = vec![lent.clone()];
        let mut at = 0;
        while let Some(t) = seen.get(at).cloned() {
            at += 1;
            let mut held = Vec::new();
            self.borrow_positions(&t, &mut held);
            for p in held {
                if let Ty::Borrow(Mutability::Mut, to, _) = p
                    && !seen.contains(&to)
                {
                    seen.push(*to);
                }
            }
        }
        seen
    }

    /// What a call's answer of type `ret` depends on of the shapes of the storage `own` and of what
    /// that reaches through its borrows (R-ShapeStable clause 7): those it can borrow into (clause
    /// 10), each of the storage it lies in. A clause's frame is not among them.
    fn shape_lent(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        ret: &Ty,
        own: &BTreeSet<usize>,
    ) -> BTreeSet<usize> {
        let mut there = ctx.storage_reach(flow, own);
        there.retain(|&s| {
            ctx.locals[s].kind != LocalKind::Frame
                && !self.hides_only(ctx, s)
                && (ctx.stood_ty(s)).is_none_or(|t| self.idx.may_borrow_into_own_shape(ret, t))
        });
        self.shape_of(ctx, there, false)
    }

    /// What a call's answer of type `ret` that declares no origins may hold of arguments of types
    /// `pts` and origins `origins` (R-Escape clause 2): of the storage a borrow lends that no borrow
    /// in `ret` can point at, only what that storage holds. Every type that hides one, a type
    /// parameter, a handle, code or a box of it, may point anywhere.
    fn pointed_at(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        ret: &Ty,
        (pts, origins): (&[Ty], &[BTreeSet<usize>]),
    ) -> BTreeSet<usize> {
        let open = |t: &Ty| {
            let mut named = Vec::new();
            super::tywalk::ty_params(t, &mut named);
            !named.is_empty()
        };
        let mut borrows = Vec::new();
        self.borrow_positions(ret, &mut borrows);
        let plain = !open(ret) && borrows.iter().all(|b| matches!(b, Ty::Borrow(..)));
        // Nor of what lies further in, past the borrows that storage holds.
        let raw = |x: usize| (ctx.stood_ty(x)).is_none_or(|t| open(t) || self.idx.holds_foreign(t));
        let keeps = |x: &usize| {
            self.may_hold(ctx, flow, Some(ret), *x)
                || match ctx.nodes.loans.get(x) {
                    Some(l) => l.base.union(&l.behind).any(|&b| raw(b)),
                    None => raw(*x),
                }
        };
        (origins.iter().enumerate())
            .flat_map(|(i, o)| match pts.get(i) {
                Some(p @ Ty::Borrow(..))
                    if plain && !open(p) && self.lends_held_only(ret, Some(p), None) =>
                {
                    let mut held = ctx.reach_handed(flow, &ctx.contents(flow, o));
                    held.retain(keeps);
                    held
                }
                _ => ctx.reach_handed(flow, o),
            })
            .collect()
    }

    /// R-Home for capability `c` supplied for `p` of `unit`: the slot of `p`'s region (`_`
    /// unless it declares one) and the region `c` serves there. Only `heap` serves `heap`; a
    /// capability serving another region is reported.
    fn cap_serves<'c>(
        &mut self,
        unit: &str,
        p: &'c CapParam,
        c: &'c CapInfo,
        span: Span,
    ) -> Option<(&'c str, &'c str)> {
        let r = c.sig.region.as_deref()?;
        let slot = p.region.as_deref().unwrap_or(AMBIENT);
        if slot == prelude::HEAP && r != prelude::HEAP {
            let (n, e) = (&p.name, &p.effect);
            let msg = format!(
                "capability `{n}` serves region `{r}`, but `{unit}` declares `{n}: {e}[heap]`"
            );
            // The caller's own, which an `in heap` in its row makes the heap's.
            let hint = if r == AMBIENT {
                format!("; write `{n}: {e}[heap]` in the row of both, and of what calls them")
            } else {
                String::new()
            };
            self.err(Rule::Home, span, msg + &hint);
            return None;
        }
        Some((slot, r))
    }

    /// R-Home at a call of `callee`: `what`, in region `r`, fixes `slot` of `inst` when
    /// `admits`. A slot fixed to another region is reported, `ambient` wording how `_` was.
    fn home_fix(
        &mut self,
        inst: &mut RegionInst,
        (slot, r): (&str, &str),
        what: &dyn Fn() -> String,
        admits: bool,
        (callee, ambient): Words<'_>,
        span: Span,
    ) {
        if let Some((a, w)) = inst.fix(slot, r, what, admits) {
            let which = if slot == AMBIENT {
                ambient(a)
            } else {
                format!("region `{slot}` of `{callee}` to `{a}`")
            };
            let msg = format!("{} is in region `{r}`, but {w} fixes {which}", what());
            self.err(Rule::Home, span, msg);
        }
    }

    /// R-Home's one instantiation (clause 4), at a call, a `with` and a glue instance of
    /// `words.0`: after what `inst` holds, the region each capability `got` serves for its
    /// parameter in `caps` and those its effect instance names, then those each argument type
    /// of `tys` has where its parameter type of `params` names a slot, in that order, each
    /// fixing its slot as `home_fix` does.
    pub(super) fn fix_call_slots<'t>(
        &mut self,
        (inst, slots): (&mut RegionInst, CallSlots),
        (caps, got): (&[CapParam], &[CapInfo]),
        (params, tys): (impl Iterator<Item = &'t Ty>, &[Ty]),
        (admits, words): (&dyn Fn(&str) -> bool, Words<'_>),
        span: Span,
    ) {
        let amb = self.ambient_reg();
        for (p, c) in caps.iter().zip(got) {
            let what = || format!("capability `{}`", p.name);
            if let Some(home) = self.cap_serves(words.0, p, c, span) {
                // R-Home clause 5: a callback's or closure's type was fixed where it was
                // written but for its own `for<…>` binders (and `_`, fixed above), so a
                // capability supplied for a parameter declaring another region must serve it.
                if let CallSlots::Callback { .. } = slots
                    && !admits(home.0)
                    && home.0 != AMBIENT
                    && home.0 != home.1
                {
                    let (n, e) = (&p.name, &p.effect);
                    let (want, got) = home;
                    let msg = format!(
                        "capability `{n}` serves region `{got}`, but `{}` declares `{n}: {e}[{want}]`",
                        words.0
                    );
                    self.err(Rule::Home, span, msg);
                } else {
                    self.home_fix(inst, home, &what, admits(home.0), words, span);
                }
            }
            if let CallSlots::Callback { caps_ok: false } = slots {
                continue;
            }
            let carries = |e: &str| self.idx.carries_region(e);
            for (slot, r) in cap_region_pairs(p, c, (&carries, amb)) {
                let slot = slots.slot(&slot);
                self.home_fix(inst, (slot, &r), &what, admits(slot), words, span);
            }
        }
        for (i, (pt, t)) in params.zip(tys).enumerate() {
            let mut pairs = Vec::new();
            region_pairs(pt, t, (&|e| self.idx.carries_region(e), amb), &mut pairs);
            let what = || format!("argument {}", i + 1);
            for (slot, r) in pairs {
                let slot = slots.slot(&slot);
                self.home_fix(inst, (slot, &r), &what, admits(slot), words, span);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_call(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (callee, site): (&str, Option<ExprId>),
        targs: &[(Ty, Span)],
        caps: &[CapArg],
        args: &[Expr],
        span: Span,
        expected: Option<&Ty>,
    ) -> ExprInfo {
        // No local is named like a built-in (W-Name): the name is one wherever it is called.
        if let Some(name) = Builtin::from_name(callee) {
            let site = BuiltinSite {
                name,
                targs,
                caps,
                args,
                span,
                expected,
                id: site,
            };
            let info = self.check_builtin(ctx, flow, &site);
            if !name.spec().quiet {
                self.forget_unknown_writes(ctx, flow);
            }
            return info;
        }
        // A local name shadows every item: it is a closure or a callback parameter.
        let (unbound, local) = match ctx.lookup(callee) {
            None => (true, None),
            Some(&Binding::Local(id)) => (false, Some(id)),
            Some(Binding::Cap(_) | Binding::Region(_)) => (false, None),
        };
        if unbound && self.idx.variant(callee).is_some() {
            let exp = expected;
            return self
                .check_variant_lit(ctx, flow, callee, targs, caps, args, None, exp, false, span);
        }
        match local {
            Some(id) => {
                self.check_closure_call(ctx, flow, (id, callee, site), targs, caps, args, span)
            }
            None => {
                self.check_fn_call(ctx, flow, (callee, site), targs, caps, args, span, expected)
            }
        }
    }

    /// A call of local `id` named `callee`: a closure, called by its summary, or a callback
    /// parameter, whose edges are its caller's, bounded by its envelope.
    #[allow(clippy::too_many_arguments)]
    fn check_closure_call(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (id, callee, site): (usize, &str, Option<ExprId>),
        targs: &[(Ty, Span)],
        caps: &[CapArg],
        args: &[Expr],
        span: Span,
    ) -> ExprInfo {
        let what = format!("`{callee}`");
        if !targs.is_empty() {
            self.err(Rule::TypeArity, span, "closures take no type arguments");
        }
        let (lty, closure) = (ctx.locals[id].ty().clone(), ctx.locals[id].closure.clone());
        let dyn_box = dyn_callee(&lty);
        let boxed = dyn_box.is_some();
        let cb = match (&lty, dyn_box) {
            (Ty::Fn(cb), _) => &**cb,
            (_, Some((_, _, cb))) => cb,
            _ => {
                // A value of a type parameter is called through its bound's `call` op, which the
                // surface elaborates `f(x)` to (surface.md §5): only Core W writes this call. A
                // borrow of one is not callable for the same reason.
                let mut base = &lty;
                while let Ty::Borrow(_, inner, _) = base {
                    base = inner;
                }
                let why = match base {
                    Ty::Param(p) if self.call_op_bound(p) => {
                        format!(
                            ": a value of type parameter `{p}` is called through its bound's `call` op"
                        )
                    }
                    Ty::Param(p) => format!(": type parameter `{p}` has no `Fn` bound"),
                    _ => String::new(),
                };
                if lty != Ty::Error {
                    self.err(Rule::Type, span, format!("`{callee}` is not callable{why}"));
                }
                return ExprInfo::of(Ty::Error);
            }
        };
        // A `dyn` box is owned: calling a moved one is a use after move.
        if matches!(lty, Ty::Dyn(..)) && !self.use_local(ctx, flow, id, true, span) {
            return ExprInfo::of(Ty::Error);
        }
        // A `dyn mut` box's call writes its environment: it needs the box or an `&mut` of it,
        // and it is a write of the box's storage (R-Dyn clause 8).
        if let Some((r, Mutability::Mut, _)) = dyn_box {
            if matches!(lty, Ty::Borrow(Mutability::Shared, ..)) {
                let msg = format!(
                    "`{callee}` is a `&` of a `dyn mut` box, whose calls write its environment: call it through `&mut` or the box itself"
                );
                self.err(Rule::Dyn, span, msg);
            }
            let l = &ctx.locals[id];
            if l.captured && matches!(l.kind, LocalKind::Var(_)) && matches!(lty, Ty::Dyn(..)) {
                ctx.cap_writes.insert(CapWrite::Local(id));
            }
            let r = Storage::Region(r.to_string());
            self.region_write(ctx, flow, r, span);
        }
        let FnTy {
            rparams: rps,
            caps: cb_caps,
            params: pts,
            ret,
            ..
        } = cb;
        if cb_caps.is_empty() && !caps.is_empty() {
            let msg = "closures take no capability list; they capture";
            self.err(Rule::Arity, span, msg);
        }
        let sum = optimistic(&self.idx, &[], self.start_bounds(cb_caps, None, false));
        let (got, caps_ok) = if cb_caps.is_empty() {
            (Vec::new(), true)
        } else {
            let Some(got) = self.resolve_caps(ctx, flow, caps) else {
                return ExprInfo::of(Ty::Error);
            };
            let ok = self.match_cap_params_subst(cb_caps, &[], &got, span, &what);
            let captures = flow.origins(id).clone();
            self.supply_check(
                Some((ctx, flow)),
                (&what, cb_caps, true, None),
                (caps, (&[], &[]), &captures),
                &got,
                &sum,
                span,
            );
            (got, ok)
        };
        // A closure may write through what it captures, and its capabilities' clauses
        // through their state.
        let held: Vec<usize> = std::iter::once(id)
            .chain(got.iter().filter_map(|c| c.node))
            .collect();
        let borrowed = (site.filter(|_| boxed && !args.is_empty()))
            .map(|site| self.hold_callee(ctx, flow, (id, callee), &lty, (site, span)));
        let footed = (&pts[..], &[][..], &[][..]);
        let types = (ArgTypes::Deferred, Seed::NONE);
        let mut a = self.check_args_footed(ctx, flow, footed, types, args, span, &what, &held);
        if let Some(mark) = borrowed {
            let callee_id = ctx.pending[mark];
            let (t, o) = (ctx.locals[callee_id].ty(), flow.origins(callee_id));
            self.value_deps(ctx, flow, (t, o), "the callee of this call", span);
            self.child_written_use(ctx, flow, callee_id, span);
            ctx.release(flow, mark);
        }
        // A callback's or `dyn` box's body stores no borrow (W-ClosureBorrow clause 5, R-Dyn
        // clause 4), so none of its arguments stores into another. A closure's runs here, below,
        // on what the operands lend: a borrow it stores takes its own loan where it is taken.
        if closure.is_some() {
            a.kept.fill(None);
            a.locks = true;
            self.cross_args(ctx, flow, &a, &[], span);
        }
        // A closure's body runs here (below) and forgets what it writes as it runs; a callback's
        // or `dyn` box's body is unknown, so what it may write is forgotten now.
        let ran: &[usize] = if closure.is_some() { &[] } else { &held };
        let call = ((ran, false), (args, &a.tys[..]));
        self.forget_call(ctx, flow, call, (&a.closures, &a.origins), (&[], &[]));
        if !cb_caps.is_empty() {
            self.recheck_caps(ctx, flow, caps, &got);
        }
        // `_` in a callback's type is this unit's ambient region, fixed at its entry: no
        // region a `with` activates later instantiates it.
        let mut inst = RegionInst::default();
        inst.fix(
            AMBIENT,
            self.ambient_reg(),
            &|| format!("`{callee}`'s type"),
            true,
        );
        let ambient = |_: &str| "`_` to the ambient region at this function's entry".into();
        let words = (callee, &ambient as &dyn Fn(&str) -> String);
        let admits = |slot: &str| rps.iter().any(|rp| rp == slot);
        let at = (&mut inst, CallSlots::Callback { caps_ok });
        let callee_caps = (&cb_caps[..], &got[..]);
        self.fix_call_slots(
            at,
            callee_caps,
            (pts.iter(), &a.tys),
            (&admits, words),
            span,
        );
        let cb_region = inst.renamed();
        for ((pt, t), arg) in pts.iter().zip(&a.tys).zip(args) {
            if inst.unfailed(pt) {
                self.expect_ty(&pt.map_regions(&cb_region), t, arg.span);
            }
        }
        if caps_ok {
            self.cap_instance_check((cb_caps, &got), &[], (&inst, &cb_region), span, &what);
        }
        let mut eff = std::mem::take(&mut a.eff);
        // What a `dyn` call found before its arguments was asked after them, above.
        if borrowed.is_none() {
            self.check_deps(ctx, flow, id, span);
        }
        // A body in view runs below, and takes there each edge it takes through what it is
        // supplied (R-Call clause 3): `sum` says none. One that is not may take any (clause 2).
        let seen = closure.as_ref().map(|_| &sum);
        let mut here = call_eff(&got, seen, Reach::default(), ctx.shield);
        let callback = ctx.callback_of(callee).map(str::to_string);
        // No type says what an unseen body does as cleanup: it may suspend on all it is handed.
        // A function's callback parameter is its caller's to answer for, who supplies the
        // closure; a clause's has no such caller, and a `dyn` box's body is seen by none.
        match &callback {
            _ if closure.is_some() => {}
            Some(g) if ctx.clause.is_none() => {
                for (i, c) in got.iter().enumerate() {
                    let on = c.entered().filter(|u| here.susp_on.contains(u));
                    here.cleanup_handed
                        .extend(on.map(|u| (g.clone(), i, u)).collect::<Vec<_>>());
                }
            }
            _ => here.cleanup_on = here.susp_on.clone(),
        }
        // Nor which of them it enters beside a task.
        let unseen = closure.is_none() && (callback.is_none() || ctx.clause.is_some());
        if unseen && !got.is_empty() {
            let ran = Ran {
                who: callee,
                got: &got,
                tys: &a.tys,
                origins: &a.origins,
                code: CodeArgs::default(),
            };
            let declared: Vec<Ty> = pts.iter().map(|t| t.map_regions(&cb_region)).collect();
            let declared = self.declared_puts(&declared, self.scope.tparams.tps());
            for (c, b) in got.iter().zip(&sum.bounds) {
                let mut by = Written {
                    puts: declared.clone(),
                    ..Written::default()
                };
                // No task enters one whose token may stay on this thread, and what another's
                // clauses write no task does.
                if b.assumed().portable_token() {
                    for d in got.iter().filter(|d| d.uid != c.uid) {
                        self.clauses_write(ctx, d, &mut by);
                    }
                }
                self.enters_beside((ctx, flow), ran, c, by, span);
            }
        }
        // A closure passed here may run during this call: its edges are taken here.
        for c in a.closures.iter().flatten() {
            self.record_inside(&c.eff, span);
            here.join_here(c.eff.clone());
        }
        here.calls.extend(ctx.callback_args(args));
        // A callback's or `dyn` box's body is typed by this signature, as instantiated here.
        let declared: Vec<Ty> = pts.iter().map(|t| t.map_regions(&cb_region)).collect();
        match (&closure, callback) {
            // Its body runs here, after the call's own checks (below), and may give the
            // callbacks it calls what this call gives it.
            (Some(c), _) => {
                ctx.pin_callbacks(&c.eff.calls, &Pin::giving(&got));
            }
            (None, Some(g)) => {
                // A callback parameter: its edges are the caller's, bounded by the envelope.
                (here.given).extend((got.iter().enumerate()).map(|(i, c)| (g.clone(), i, Some(c.uid))));
                ctx.pin_callbacks([&g], &Pin::giving(got.iter()));
                Unseen::Callback(&g).run(&mut here);
                self.unseen_body_writes(ctx, flow, &declared, span);
                self.pin_handed(ctx, flow, &here.calls, (&a.origins, &declared), span);
            }
            (None, None) if boxed => {
                let call = (callee, &declared[..], span);
                self.dyn_call(ctx, flow, call, cb_caps, &a, &mut here);
                // The dispatch may recurse, so the callee's frame is a chunk of the supplied
                // `Alloc`, taken at every such call (R-FrameAlloc clause 12).
                let alloc = self.idx.frame_cap(cb_caps);
                if !here.susp.is_empty()
                    && let Some(j) = alloc
                    && let (Some(c), Some(arg)) = (got.get(j), caps.get(j))
                {
                    if let Some(id) = site {
                        self.literals.frames.insert(id, j);
                    }
                    self.frame_alloc_tail(c, arg.span, "a boxed closure's frame");
                    // It goes back once the call is done, after any move of the task the call
                    // makes (R-Migrate clause 2).
                    if here.migrates() {
                        let doing = format!(
                            "calling `{callee}` may move the task to another thread while its frame is a chunk of the capability supplied for `{}`, which takes it back once the call is done",
                            cb_caps[j].name
                        );
                        self.frame_hold_check(ctx, flow, c, &here.strict_why(), (span, &doing));
                    }
                }
            }
            (None, None) => self.err(
                Rule::FnValue,
                span,
                format!("`{callee}` is a fn value with no known summary: only closures bound by `let`, callback parameters and boxed closures (`Box<dyn Fn(…) -> …>`) can be called"),
            ),
        }
        // The call enters what it hands the closure (`fn_value_call`): its envelope's extent,
        // and a body it does not see entering what its arguments carry here; a closure's body
        // enters what it uses where it runs, below.
        let all: Vec<usize> = (0..args.len()).collect();
        let env = cb.limit.as_ref().filter(|_| caps_ok);
        let call = (callee, env, (&cb_caps[..], &got[..]));
        if closure.is_none() {
            let at = (span, what.as_str());
            here.join(self.fn_value_call(ctx, flow, call, Body::Unseen, (&all, a.parts()), at));
            let parts = (&a.tys[..], &a.holders[..], &a.origins[..], &a.lent[..]);
            self.unseen_store(ctx, flow, parts, &|_| true, span);
        }
        let mut handed = a.origins.clone();
        handed.push(flow.origins(id).clone());
        // A closure's body runs here, after the call's own checks (on the state the call
        // enters with), on the state here: what it stores lands where it stores it, each exit
        // where it goes, and its result borrows what it does here.
        let leaves = closure.is_none() && caps_ok;
        let at = format!("calling `{callee}`");
        let u = Use {
            entry: Some(&here),
            handed: &handed,
            met: Met::Typed(&a.closures, &a.tys, Some(id)),
        };
        let loans = self.run_point(ctx, flow, (&here, u), span, &at);
        here.loans.join(loans);
        let ran = match &closure {
            Some(sig) => {
                let args = RunParams::Args(&a.origins, &a.tys);
                let args = (args, (&cb_region as &dyn Fn(&str) -> String, span));
                let (e, ret) = self.run_closure_here(ctx, flow, &sig.site, &got, args);
                let body = Body::Ran {
                    run: &e,
                    made: &sig.eff,
                };
                let at = (span, what.as_str());
                self.fn_value_call(ctx, flow, call, body, (&all, a.parts()), at);
                eff.join(e);
                ret
            }
            None => BTreeSet::new(),
        };
        self.bound_calls(ctx, flow, &here.calls, span);
        eff.join(here);
        if leaves {
            self.left_by_callback(ctx, flow, (callee, cb_caps, &sum.bounds, &got), span);
        }
        let cb_ret = ret.map_regions(&cb_region);
        // The body reads through the borrows it is given as they are here (R-Escape clause 1).
        let mut origins = ctx.reach_handed(flow, &a.all_origins());
        origins.extend(ran);
        ExprInfo::new(cb_ret, eff).with_origins(origins)
    }

    /// R-Dyn clause 10: a call of `dyn` box `callee`, or of a borrow of one (local `id` of type
    /// `ty`), finds the box before its arguments run, so it holds a shared borrow of it while
    /// they do, as an argument `&callee` before them would. Returns the pending operand's mark.
    fn hold_callee(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (id, callee): (usize, &str),
        ty: &Ty,
        (site, span): (ExprId, Span),
    ) -> usize {
        let at = |kind| Expr {
            kind,
            span,
            id: site,
        };
        let name = at(ExprKind::Var(callee.to_string()));
        let (place, t) = match ty {
            Ty::Borrow(_, t, _) => (at(ExprKind::Deref(Box::new(name), Vec::new())), &**t),
            t => (name, t),
        };
        // What the box holds, through a borrow of it what that borrow holds, and the box's loan.
        let mut origins = self.place_origins(ctx, flow, &place);
        origins.extend(flow.origins(id).iter().copied());
        // The loan is known by the call's id and named by `place`.
        self.take_loan(ctx, flow, &place, &place, false, false, &mut origins);
        let info = ExprInfo::of(Ty::Borrow(Mutability::Shared, Box::new(t.clone()), None))
            .with_origins(origins);
        ctx.hold(flow, &info, || format!("the callee {callee}"), span)
    }

    /// Whether type parameter `p`'s bound names a trait with a `call` op (`std::fun`'s
    /// `Fn0`–`Fn3`), through which a value of `p` is called.
    fn call_op_bound(&self, p: &str) -> bool {
        (tp_lookup(self.scope.tparams.tps(), p)).is_some_and(|tp| {
            (tp.bound.canon.iter())
                .filter_map(|c| self.idx.effect_decl(&c.effect))
                .any(|e| e.ops.iter().any(|op| op.name == "call"))
        })
    }

    /// A closure's body run where it is called by name, on the state there: its names resolve
    /// as at the literal (through a name layer: a capability to its current information here,
    /// the regions activated there), its region binders are the regions this call
    /// instantiates them with (`inst`), its capability parameters the ones it supplies, its
    /// parameters what `params` says, and what it stores lands where it stores it. The code in
    /// scope here stays in scope, for what is live across the call. Returns its effect and
    /// what its result borrows.
    #[allow(clippy::too_many_arguments)]
    fn run_closure_here(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        site: &ClosureSite,
        got: &[CapInfo],
        (params, (inst, span)): RunAt<'_>,
    ) -> (Eff, BTreeSet<usize>) {
        let (depth, n0) = (ctx.scopes.len(), ctx.locals.len());
        // The literal's names, the innermost binding of each, innermost last.
        let aliases = (ClosureSite::resolved(&site.names).into_iter().rev())
            .map(|i| site.names[i].clone())
            .collect();
        ctx.layers.push(NameLayer {
            from: depth,
            aliases,
            names: Rc::clone(&site.visible),
        });
        let binders = (site.rparams.iter().zip(&site.fty.rparams))
            .map(|(r, rid)| (r.clone(), Binding::Region(inst(rid))))
            .collect();
        ctx.scopes.push(binders);
        let caps = (site.fty.caps.iter().zip(got))
            .map(|(p, c)| (p.name.clone(), Binding::Cap(Box::new(c.clone()))))
            .collect();
        ctx.scopes.push(caps);
        ctx.scopes.push(Scope::default());
        let feet = ctx.param_foots.len();
        let (mut lent, mut brought) = (Vec::new(), BTreeSet::new());
        let mut given: BTreeSet<usize> = BTreeSet::new();
        for (i, p) in site.params.iter().enumerate() {
            let ty = (site.fty.params.get(i)).map_or(Ty::Error, |t| t.map_regions(inst));
            match params {
                RunParams::Args(args, tys) => {
                    // One that is or borrows an owner binds the region its argument owns, its
                    // brand (R-Home clause 6): it has the argument's type.
                    let ty = match tys.get(i) {
                        Some(t) if binds_region(&ty) => t.clone(),
                        _ => ty,
                    };
                    let id = self.declare(ctx, flow, &p.name, ty, None, p.span);
                    let o = args.get(i).cloned().unwrap_or_default();
                    flow.set_origins(&ctx.locals, id, o);
                }
                RunParams::Lent((_, holder), _) => {
                    let region = binds_region(&ty).then(|| self.fresh_region(ctx, &p.name));
                    // A borrow of the payload depends on the backings its owners brought, as one
                    // of the lent storage would: they are in view in the body, so each use of
                    // such an owner enters them where it runs (R-Owner clause 9), in a child the
                    // body spawns too.
                    let backs = ctx.backings(flow, holder);
                    brought.extend(backs.iter().filter_map(|b| b.node));
                    let first = ctx.locals.len();
                    let (id, _) = self.declare_param(ctx, flow, (&p.name, region), ty, p.span);
                    flow.add_origins(&ctx.locals, id, brought.iter().copied());
                    // The body writes through its parameter what the holder's `&mut`s point to:
                    // the parts it is lent hold what a capture may have been given among them,
                    // and with it the holder's own, which a write there goes through as well.
                    let held = flow.reach(holder);
                    if held.iter().any(|l| ctx.may_hold_only(l)) {
                        given = ctx.gone_through(&held);
                        for r in first..ctx.locals.len() {
                            if ctx.locals[r].kind == LocalKind::Referent {
                                flow.add_origins(&ctx.locals, r, given.iter().copied());
                            }
                        }
                    }
                    // What a value of a type parameter in the payload holds has no stand-in of its
                    // own: the payload's holds what the mutex does.
                    let payload = (first..ctx.locals.len())
                        .find(|&r| ctx.locals[r].kind == LocalKind::Referent);
                    if let Some(r) = payload
                        && let Ty::Borrow(_, t, _) = ctx.locals[first].ty().clone()
                        && self.carries_borrow(&t)
                        && self.idx.holds_param(&t)
                    {
                        let inner: BTreeSet<usize> = (holder.iter())
                            .flat_map(|&h| ctx.held_in(flow, h).into_owned())
                            .filter(|o| !brought.contains(o) && !holder.contains(o))
                            .collect();
                        flow.add_origins(&ctx.locals, r, inner.iter().copied());
                        given.extend(inner);
                    }
                    lent.extend(first..ctx.locals.len());
                    // The lock is a call of the body on the payload: what it writes through its
                    // parameter is its footprint (`end_lock`).
                    let referents = self.mut_reach(ctx, flow, flow.origins(id).clone());
                    ctx.param_foots.push(ParamFoot {
                        index: usize::MAX,
                        local: id,
                        written: referents.clone(),
                        referents,
                        foot: Footprint::NONE.clone(),
                        moves: false,
                    });
                }
            }
        }
        // The payload's parts, and what each reaches before the body runs: one that reaches a
        // lent node only after it holds a borrow of the payload the body stored into it.
        let lock = match params {
            RunParams::Lent((mutex, holder), landings) => Some(Rc::new(LockRun {
                scopes: depth,
                level: ctx.level,
                before: (lent.iter().copied())
                    .filter(|&r| ctx.locals[r].kind == LocalKind::Referent)
                    .map(|r| (r, flow.reach(flow.origins(r))))
                    .collect(),
                lent,
                brought,
                given,
                mutex: mutex.clone(),
                holder: holder.clone(),
                landings: landings.to_vec(),
                end: site.body.end,
                span,
            })),
            RunParams::Args(..) => None,
        };
        ctx.locks.extend(lock.clone());
        let ret = site.fty.ret.map_regions(inst);
        let outer_ret = ctx.ret_ty.replace(ret.clone());
        // Its `return` returns from it, which declares no result facts: the enclosing body's
        // are judged at its own returns only (R-EnsureFact clause 2).
        let outer_ensures = std::mem::take(&mut ctx.ensures);
        let outer_body = std::mem::replace(&mut ctx.body_scope, ctx.scopes.len());
        // Loops stay: a body's `break` is W-Exit at its literal, and a guard outside the call
        // runs at an abort inside it in its own site's context.
        let outer_unsafe = std::mem::replace(&mut ctx.unsafe_depth, 0);
        let outer_active = std::mem::replace(&mut ctx.active, site.active.clone());
        let outer_exit = flow.exits.remove(&(OUTER, false));
        let body = &site.body;
        let outer_run = self.run_at.replace(span);
        let info = self.check_block_typed(ctx, flow, body, Some(&ret));
        self.run_at = outer_run;
        let (mut eff, mut origins) = (info.eff, info.origins);
        if let Some((mut rf, vals)) = flow.exits.remove(&(OUTER, false)) {
            for v in vals {
                origins.extend(v.origins.iter().copied());
            }
            (rf.facts).retain_locals(&ctx.fields.borrow(), |id| id < n0);
            self.absorb(ctx, flow, rf, span);
        }
        eff.join(self.end_scope(ctx, flow, (Point::End(body.id), body.end)));
        if let Some(run) = lock {
            ctx.locks.pop();
            self.end_lock(ctx, flow, &run);
            ctx.param_foots.truncate(feet);
            // An unseen backing the body ran through the payload runs, for the code here, on
            // what the holder reaches: its stand-in names that from here on, as a closure's
            // export renames one onto its captures (R-Unseen clause 1).
            let held = flow.reach(&run.holder);
            for b in std::mem::take(&mut eff.backs) {
                let nodes = (ctx.nodes.unseen.borrow().get(&b))
                    .filter(|s| s.nodes.iter().any(|n| run.lent.contains(n)))
                    .map(|s| {
                        let kept = s.nodes.iter().filter(|n| !run.lent.contains(n)).copied();
                        kept.chain(held.iter().copied())
                            .collect::<BTreeSet<usize>>()
                    });
                match nodes {
                    Some(n) => eff.backs.insert(self.stand_in(ctx, n, false)),
                    None => eff.backs.insert(b),
                };
            }
        }
        if let Some(x) = outer_exit {
            flow.exits.insert((OUTER, false), x);
        }
        ctx.active = outer_active;
        ctx.unsafe_depth = outer_unsafe;
        ctx.body_scope = outer_body;
        ctx.ret_ty = outer_ret;
        ctx.ensures = outer_ensures;
        ctx.scopes.truncate(depth);
        ctx.layers.pop();
        (eff, origins)
    }

    /// The end of `run`, the lock, on path `flow`: where the callback's body returns, or an
    /// abort leaves it (`unwind`). The payload ends (`lock_ends`), and what the body stored
    /// behind the lent parameter, the lender's storage holds. An owner there that it allocated
    /// through or released entered the backings in view here where it did; one whose backing is
    /// out of view here is this code's caller's to enter (R-Owner clause 9), with the loans held
    /// where it ran (decision 3625), so what the payload is reached through says so
    /// (`Marks::backed`, `Marks::backed_loans`).
    pub(super) fn end_lock(&mut self, ctx: &mut Ctx, flow: &mut Flow, run: &LockRun) {
        if flow.dead {
            return;
        }
        let LockRun {
            lent,
            before,
            brought,
            given,
            holder,
            landings,
            span,
            ..
        } = run;
        // What the body wrote through the `&mut`s the payload holds, it wrote of what the mutex
        // reaches, as a callee handed the payload would.
        let past = (lent.first()).is_some_and(|&p| {
            let foot = ctx.param_foots.iter().find(|pf| pf.local == p);
            foot.is_some_and(|pf| match ctx.locals[p].ty() {
                Ty::Borrow(_, payload, _) => self.writes_past(payload, &pf.foot),
                _ => false,
            })
        });
        if past {
            let cause =
                "the body run under the lock, which may write through what the payload holds";
            let none = BTreeSet::new();
            let cause = (cause.to_string(), *span);
            self.lock_ends_loans(ctx, flow, (&run.mutex, holder), &none, cause);
        }
        let gained: BTreeSet<usize> = (lent.iter())
            .flat_map(|&r| flow.reach(&(flow.origins(r) - brought)))
            .filter(|o| !lent.contains(o) && !given.contains(o))
            .collect();
        // The payload is the lent storage no other lent storage reached: what lies behind it
        // (a `Buf`'s elements) pointing at itself is R-Store's write-back, as for a local's.
        let top: Vec<usize> = (before.iter())
            .filter(|(r, _)| before.iter().all(|(_, was)| !was.contains(r)))
            .map(|&(r, _)| r)
            .collect();
        self.lock_ends(ctx, flow, run, &top);
        for &x in holder {
            let mut kept: BTreeSet<usize> = (gained.iter().copied())
                .filter(|&o| self.may_hold(ctx, flow, ctx.stood_ty(x), o))
                .collect();
            ctx.keep_starts(&gained, &mut kept);
            self.glue_store(ctx, flow, x, &kept, *span);
            self.gain_origins(ctx, flow, (x, &[]), &kept, *span);
        }
        // What it stored behind the payload's own `&mut`s lies where those point (clause 9).
        let below: BTreeSet<usize> = (lent.iter().skip(2))
            .flat_map(|&r| flow.reach(&(flow.origins(r) - brought)))
            .filter(|o| gained.contains(o))
            .collect();
        if !below.is_empty()
            && let Some(Ty::Borrow(_, payload, _)) = lent.first().map(|&r| ctx.locals[r].ty())
        {
            let held = holder
                .iter()
                .flat_map(|&x| ctx.held_in(flow, x).into_owned());
            let past = self.written_past(ctx, flow, payload, &held.collect());
            self.add_origins(ctx, flow, &past, &below, None, *span);
        }
        let mut stored = (lent.iter()).flat_map(|&r| flow.stores.range((r, 0)..=(r, usize::MAX)));
        if stored.any(|((_, o), _)| lent.contains(o))
            && let Some(Ty::Borrow(_, t, _)) = lent.first().map(|&r| ctx.locals[r].ty().clone())
        {
            self.payload_store(ctx, flow, (&t, holder), *span);
        }
        // Past a handle the payload is region storage: what the body stored there is stored
        // into a value already in the region (R-Store clause 3, R-RegionRef clause 3); an
        // `Rc` cell, which every copy of the handle reaches, takes no borrow (clause 2).
        // Where the payload may lie past several handles, each is stored into.
        for landing in landings {
            match landing {
                Landing::Region(binder, Some(into)) => {
                    let binder = binder.as_ref().copied().map_err(String::as_str);
                    let at = RegionStore::Overwrite(Some(into));
                    self.region_store(ctx, flow, binder, (into, &gained), at, *span);
                }
                Landing::Region(_, None) | Landing::Rc => {}
            }
        }
        if !gained.is_empty() && landings.iter().any(|l| matches!(l, Landing::Rc)) {
            let msg =
                "a borrow is stored outside local storage, where its origin cannot be confined";
            self.err(Rule::Store, *span, msg);
        }
        let m = ctx.marks_of(lent.iter().copied());
        if m.backed {
            ctx.mark_backed(flow.reach(holder));
        }
        if !m.backed_loans.is_empty() {
            ctx.mark_backed_loans(flow.reach(holder), &m.backed_loans);
        }
        // A borrow the payload holds that the body copied out through its captures borrows, from
        // here on, what the mutex's storage does (decision 3725). The payload's own storage
        // ended: what still names it borrows nothing of it.
        let inner: BTreeSet<usize> = (holder.iter())
            .flat_map(|&h| flow.origins(h).iter().copied())
            .collect();
        for (&r, image) in lent.iter().skip(1).zip([BTreeSet::new(), inner]) {
            flow.rename_into(&ctx.locals, r, &image, lent);
        }
    }

    /// W-ClosureBorrow clause 9 × R-Escape clause 10: `with_lock` lends its callback the payload
    /// for the call, so where lock `run` ends on path `flow`, the payload's own storage (`top`,
    /// of the stand-ins `lent`) ends, and so does a loan the body took through an `&mut` the
    /// payload holds. Nothing older than the body may hold one, nor the payload itself, which
    /// reached `before` what it did (`&p.a` into `p.x`): after the lock another thread may write
    /// what it lends. A value read out through the parameter reaches the payload's storage
    /// whatever it holds (`read_origins`), so where the payload holds no `&mut`, a holder counts
    /// only if its type may borrow into the payload: an `&Int` copied out of an `&Int` payload
    /// does not. Through an `&mut` it holds, code this body calls may lend what lies outside it
    /// (`first(&*q)` of a `Buf<&mut T>`, an `&Int`), which no type tells apart.
    fn lock_ends(&mut self, ctx: &Ctx, flow: &Flow, run: &LockRun, top: &[usize]) {
        let LockRun {
            lent, before, end, ..
        } = run;
        let Some(&first) = lent.first() else { return };
        let Ty::Borrow(_, payload, _) = ctx.locals[first].ty() else {
            return;
        };
        let holds_mut = self.has_mut_borrow(payload);
        let lends = |b: &usize| top.contains(b) || holds_mut && lent.contains(b);
        // Of this run alone: a body run again takes its loans again under the ids of its first
        // run, whose locals, ended since, still name them. One of the payload itself that an
        // older holder keeps is met by the payload's own node (`top`).
        let taken = (ctx.nodes.loans.range(first..)).filter(|(_, l)| l.base.iter().any(lends));
        let nodes: BTreeSet<usize> = (top.iter().copied())
            .chain(taken.map(|(&l, _)| l))
            .collect();
        let may_keep =
            |ty: Option<&Ty>| holds_mut || ty.is_none_or(|t| self.idx.may_borrow_into(t, payload));
        let older = (0..first)
            .filter(|&h| ctx.locals[h].kind != LocalKind::Loan && !flow.origins(h).is_empty())
            .filter(|&h| {
                let held = ctx.through_held(flow, flow.origins(h));
                !held.is_disjoint(&nodes) && may_keep(ctx.locals[h].storage_ty())
            });
        let itself = (before.iter())
            .filter(|(r, was)| {
                let now = flow.reach(flow.origins(*r));
                (now.iter()).any(|o| !was.contains(o) && nodes.contains(o))
                    && may_keep(Some(payload))
            })
            .map(|&(r, _)| r);
        let holders: Vec<usize> = older.chain(itself).collect();
        let ends = ScopeEnd {
            nodes: &nodes,
            what: "the lock",
            end: *end,
        };
        let _ = self.scope_end_escape(ctx, flow, &ends, None, holders);
    }

    /// A call of a body unseen here (a callback parameter's closure, a `dyn` box's literal),
    /// typed by its signature's parameter types `pts` as instantiated here, writes what they
    /// name through handles (R-Spawn clause 22), as a perform's clause does; what it writes
    /// through its captures its maker was charged with where it made it.
    pub(super) fn unseen_body_writes(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        pts: &[Ty],
        span: Span,
    ) {
        for r in self.declared_puts(pts, self.scope.tparams.tps()) {
            self.region_write(ctx, flow, r, span);
        }
    }

    /// A closure supplied for a callback that runs under bound `a` (resolved, `allowed`) is an
    /// extent bounded by it, entered where it is handed (R-BoundSupply clause 1): passed to a
    /// callee within `a` (R-Residual clause 2), or for a callback typed `within a` (R-Envelope
    /// clause 12); `rule` says which reports its residual, `what` why. The closure `c` passed
    /// as `arg` has a residual row inside the bound, divergence included, and edges inside its
    /// edges (an envelope's are R-Envelope's `ε_f`, unconstrained here). What it is handed from
    /// outside, the capabilities it captures and what it carries in (R-BoundSupply clause 2:
    /// the backings in view of the owners it enters), is held by the one test (`hold_handed`);
    /// what it brings out of this code's view, only where this code is bounded within `a`
    /// (clause 4).
    /// A callback parameter of this code, passed on or called by the closure, fits only if its
    /// own envelope is within `a` (`fn() env B <: fn() env B'` when `B within B'`) or this code
    /// is bounded within `a`: its own callers' closures are checked against that.
    fn closure_extent(
        &mut self,
        (ctx, flow): (&Ctx, &Flow),
        (what, a, allowed, rule): (&str, &str, &Bound, Rule),
        (c, origins): (Option<&ClosureSig>, &BTreeSet<usize>),
        arg: &Expr,
    ) {
        let mut passed = ctx.callback_args(std::slice::from_ref(arg));
        if let Some(c) = c {
            passed.extend(c.eff.calls.iter().cloned());
            for atom in self.row_outside(&c.eff.names(), allowed) {
                let msg =
                    format!("{what}, but its residual row contains `{atom}`, which `{a}` excludes");
                let at = c.eff.site_of(&atom).unwrap_or(arg.span);
                match &atom {
                    // A loop or recursive call is fixed; a capability's row may narrow.
                    Atom::Ground(GroundAtom::Diverge) => {
                        self.err_blamed(rule, at, msg, Vec::new(), vec![c.eff.diverge_why()]);
                    }
                    _ => self.err(rule, at, msg),
                }
            }
            // It runs inside the bounded extent, so its edges are the extent's (R-Residual
            // clause 5); an envelope's edges are R-Envelope's `ε_f` comparison (unconstrained here).
            for x in c.eff.beyond(allowed.edges) {
                let msg = format!("{what}, but {x}");
                let at = x.at.unwrap_or(arg.span);
                let notes = self.way(&x, Some(at)).into_iter().collect();
                self.err_blamed(rule, at, msg, notes, vec![x.why]);
            }
            // A closure carries the capabilities it captures (R-BoundSupply clause 2): one of an
            // effect the bound admits is handed to the callee; any other is in the residual.
            let mut held: Vec<Held> = (c.cap_sigs.iter())
                .map(|(name, sig, _)| {
                    Held::Cap(Handed {
                        sig,
                        run: Run::Charged,
                        charge: sig.atom(),
                        why: Some(match ctx.lookup(name) {
                            Some(Binding::Cap(ci)) => ci.cause(Narrowing::Row(bound_row(allowed))),
                            _ => fixed(),
                        }),
                        say: Box::new(move |bad, _| {
                            format!(
                                "{what}, but the `{}` capability `{name}` it uses has clause row {{{}}}, not within `{a}`",
                                sig.key(),
                                atom_list(bad)
                            )
                        }),
                    })
                })
                .collect();
            // What it carries in (clause 2): the backings in view of the owners it enters, run
            // charging nothing for them here. What it runs out of this code's view is
            // `unseen_run`'s (clause 4).
            let carried = match c.eff.backs.is_empty() {
                true => Vec::new(),
                false => self.carried(ctx, flow, origins).known,
            };
            held.extend(carried.into_iter().map(|b| {
                Held::Cap(Handed {
                    sig: &b.sig,
                    run: Run::Uncharged,
                    charge: b.sig.atom(),
                    why: Some(b.cause(Narrowing::Row(bound_row(allowed)))),
                    say: Box::new(move |bad, own| {
                        let (which, verb) = if own {
                            ("which it runs as an owner's backing, charging nothing for it here: its atom and clause row", "are")
                        } else {
                            ("whose clause row", "is")
                        };
                        format!(
                            "{what}, but it carries the `{}` capability, {which} {{{}}} {verb} not within `{a}`",
                            b.sig.key(),
                            atom_list(bad)
                        )
                    }),
                })
            }));
            if let Some(runs) = self.unseen_run(ctx, flow, &c.eff.backs) {
                held.push(Held::Unseen(
                    format!("{what}, but it runs {runs} this code was handed, which it does not see and nothing here holds within `{a}`: write `within {a}` on this function"),
                    ChargedBy::Extent,
                ));
            }
            // The glue of this code's type parameters it destroys runs inside the bound, charged
            // where this code is instantiated (R-NoAmbient clause 3): out of view (clause 4).
            let glue = (c.destroys.iter()).filter(|n| self.needs_drop(&Ty::Param((*n).clone())));
            held.extend(glue.map(|n| Held::Unseen(format!(
                "{what}, but it destroys values of `{n}`, whose drop glue the code instantiating this one charges, which nothing here holds within `{a}`: write `within {a}` on this function"
            ), ChargedBy::Instantiator)));
            self.enter_extent(&Extent::bounded(allowed, arg.span, &Vec::new), held);
        }
        self.callbacks_within(ctx, passed, (what, a, allowed, rule), arg.span);
    }

    /// A closure meeting a type that writes `fn(…) env B` (R-Envelope clause 12, R-BoundSupply
    /// clause 1): an extent bounded by `B`'s names and ground, entered where it meets the type,
    /// whichever site writes it (a parameter of a function or extern, of an op, a typed `let`);
    /// its edges are R-Envelope's `ε_f`, unconstrained here. `who` names the closure.
    pub(super) fn envelope_extent(
        &mut self,
        (ctx, flow): (&Ctx, &Flow),
        (who, ty): (&str, &Ty),
        (c, origins): (Option<&ClosureSig>, &BTreeSet<usize>),
        arg: &Expr,
    ) {
        let Ty::Fn(ft) = ty else { return };
        let Some(e) = &ft.limit else { return };
        let env = Bound {
            edges: Edges::ALL,
            ..self.idx.resolve_bound(e)
        };
        if env == Bound::UNBOUNDED {
            return;
        }
        let a = e.to_string();
        let what = format!("{who} has envelope `{a}`");
        let call = (what.as_str(), a.as_str(), &env, Rule::Envelope);
        self.closure_extent((ctx, flow), call, (c, origins), arg);
    }

    /// The edges callback type `ty` limits its closures to (R-Envelope clause 12): its limit's,
    /// all where it writes none or constrains no edge.
    pub(super) fn declared_edges(&self, ty: &Ty) -> Edges {
        match ty {
            Ty::Fn(f) => (f.limit.as_ref()).map_or(Edges::ALL, |e| self.idx.resolve_bound(e).edges),
            _ => Edges::ALL,
        }
    }

    /// R-Envelope clauses 1, 12: closure `c`, meeting a callback type where it is supplied for a
    /// parameter or bound to a typed `let` (`who` names it), takes edges within `env`, that
    /// type's envelope there (a callee's `ε_f`, a declared limit); only its edges within `judged`
    /// are this check's, the others another rule's at the same site. False when it takes others,
    /// reported at `span`.
    pub(super) fn supplied_within(
        &mut self,
        c: &ClosureSig,
        (env, judged): (Edges, Edges),
        who: impl FnOnce() -> String,
        span: Span,
    ) -> bool {
        let edges = c.eff.edges().intersect(judged);
        if edges.subset(env) {
            return true;
        }
        self.breaks_envelope((&c.eff, edges.minus(env)), &who(), span);
        false
    }

    /// R-Envelope: code of effect `eff`, which `who` names, takes the edges `extra`, which it is
    /// held to take none of: reported at `span`, with where and how it does.
    fn breaks_envelope(&mut self, (eff, extra): (&Eff, Edges), who: &str, span: Span) {
        if let Some(x) = eff.breach(extra) {
            let notes = self.way(&x, Some(span)).into_iter().collect();
            self.err_blamed(Rule::Envelope, span, x.against(who), notes, vec![x.why]);
        }
    }

    /// A call of a `fn` value named `callee` whose type writes envelope `env` (if any) and
    /// capability parameters `got.0`, handed `got.1` for them and the value arguments `entered`
    /// (by index into `parts`), whichever construct makes it: a call by name, or `with_lock`
    /// on the mutex's payload (R-Envelope clause 8). The envelope makes the call an entry of the
    /// closure's extent, which it hands the capabilities and what each value argument carries
    /// (R-Envelope clause 12, R-BoundSupply clause 1). A body this code does not see
    /// (`Body::Unseen`) may run every carrier of every argument: each is handed, and the owners
    /// they are, hold or borrow enter here (R-Owner clause 9, R-BoundSupply clause 2); the
    /// returned effect is that entry's. A closure literal's
    /// body (`Body::Ran`) has run here: the extent holds what that run ran that the literal did
    /// not, where it met the type (`envelope_ran`).
    #[allow(clippy::too_many_arguments)]
    fn fn_value_call(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (callee, env, got): (&str, Option<&BoundExpr>, (&[CapParam], &[CapInfo])),
        body: Body<'_>,
        (entered, parts): (&[usize], ArgParts),
        (span, what): (Span, &str),
    ) -> Eff {
        if let Some(env) = env {
            let (written, allowed) = (env.to_string(), self.idx.resolve_bound(env));
            // A closure's body is checked at the types it is written at, which see the owner.
            let handed: Vec<(usize, ChargedBy)> = match body {
                Body::Unseen => entered.iter().map(|&i| (i, ChargedBy::Extent)).collect(),
                Body::Ran { .. } => Vec::new(),
            };
            let args = (&handed[..], parts, (got.0, got.1, &[][..]));
            self.bound_supply(ctx, flow, (callee, &written, &allowed), args, span);
            if let Body::Ran { run, made } = body {
                self.envelope_ran((ctx, flow), (callee, env), (run, made), span);
            }
        }
        match body {
            Body::Unseen => {
                self.arg_backings_write(ctx, flow, entered, parts, span);
                let at = (self.at.map(Point::At), span, what);
                self.enter_arg_backings(ctx, flow, entered.iter().copied(), parts, at)
            }
            Body::Ran { .. } => Eff::default(),
        }
    }

    /// The entry of envelope `e` (R-Envelope clause 12) at a call of `callee`, a closure
    /// literal whose body ran there with effect `run` and was made with effect `made`, where
    /// the closure met the type (`envelope_extent` held that): what the run adds is what its
    /// arguments carry, its residual's new atoms within `e`'s names and ground, each carrier in
    /// view it runs by its clause row, and a stand-in for what this code was handed only where
    /// this code is
    /// bounded within `e` (R-BoundSupply clauses 1, 4, 7).
    fn envelope_ran(
        &mut self,
        (ctx, flow): (&Ctx, &Flow),
        (callee, e): (&str, &BoundExpr),
        (run, made): (&Eff, &Eff),
        span: Span,
    ) {
        let env = Bound {
            edges: Edges::ALL,
            ..self.idx.resolve_bound(e)
        };
        let a = e.to_string();
        let what = format!("`{callee}` has envelope `{a}`");
        let known = made.names();
        let added: Vec<Atom> = (run.names().into_iter())
            .filter(|x| !known.contains(x))
            .collect();
        for atom in self.row_outside(&added, &env) {
            let msg = format!("{what}, but its call here runs `{atom}`, which `{a}` excludes");
            self.err(Rule::Envelope, run.site_of(&atom).unwrap_or(span), msg);
        }
        let (what, a) = (what.as_str(), a.as_str());
        let mut held: Vec<Held> = (ctx.scoped_caps())
            .filter(|(_, c)| made.runs(c.uid).is_none())
            .filter(|(_, c)| run.runs(c.uid) == Some(Run::Uncharged))
            .map(|(name, c)| {
                Held::Cap(Handed {
                    sig: &c.sig,
                    run: Run::Uncharged,
                    charge: c.sig.atom(),
                    why: Some(c.cause(Narrowing::Row(bound_row(&env)))),
                    say: Box::new(move |bad, _| {
                        format!(
                            "{what}, but its call here runs the `{}` capability `{name}` of what its arguments carry, whose clause row {{{}}} is not within `{a}`",
                            c.sig.key(),
                            atom_list(bad)
                        )
                    }),
                })
            })
            .collect();
        let fresh: VecSet<usize> = (run.backs.iter())
            .filter(|u| !made.backs.contains(u))
            .copied()
            .collect();
        if let Some(runs) = self.unseen_run(ctx, flow, &fresh) {
            held.push(Held::Unseen(format!(
                "{what}, but its call here runs {runs} this code was handed, which it does not see and nothing here holds within `{a}`: write `within {a}` on this function"
            ), ChargedBy::Extent));
        }
        self.enter_extent(&Extent::bounded(&env, span, &Vec::new), held);
    }

    /// Each callback parameter `passed` of the code being checked, run where bound `allowed`
    /// (written `a`) holds, fits it: its envelope is within it (`fn() env B <: fn() env B'`
    /// when `B within B'`, names and ground; R-Envelope holds the edges) or this code is
    /// bounded within it (R-Residual clause 3).
    fn callbacks_within(
        &mut self,
        ctx: &Ctx,
        passed: impl IntoIterator<Item = String>,
        (what, a, allowed, rule): (&str, &str, &Bound, Rule),
        span: Span,
    ) {
        if self.bounded_within(allowed) {
            return;
        }
        for g in passed {
            if within_ignoring_edges(&self.callback_bound(ctx, &g), allowed) {
                continue;
            }
            let cure = match ctx.clause {
                Some(_) => "in the op's declaration",
                None => "or on this function",
            };
            let msg = format!(
                "{what}, but it runs callback parameter `{g}`, whose envelope is not within `{a}`, so nothing here holds its caller's closure within `{a}`: write `within {a}` on its `fn` type, {cure}"
            );
            self.err(rule, span, msg);
        }
    }

    /// The callback parameters `calls` of the code being checked, run where bound `allowed`
    /// holds, take edges within it (R-Residual clause 3): their envelopes narrow to them, unless
    /// this code is bounded within it, whose callers' closures are held to that.
    pub(super) fn callback_edges_within<'a>(
        &self,
        ctx: &mut Ctx,
        calls: impl IntoIterator<Item = &'a String>,
        allowed: &Bound,
    ) {
        if !self.bounded_within(allowed) {
            ctx.restrict_callbacks(calls, allowed.edges);
        }
    }

    /// What the closure a caller supplies for callback parameter `g` of the code being checked
    /// was held to: its declared envelope, its names and ground defaulting to the function's
    /// own bound (R-Envelope-Decl, R-Residual clause 2); a clause's, the limit its op declares,
    /// whatever the clause writes (R-Envelope clause 12).
    fn callback_bound(&self, ctx: &Ctx, g: &str) -> Bound {
        if let Some(c) = &ctx.clause {
            return (c.limits.iter())
                .find(|(p, _)| p == g)
                .map_or(Bound::UNBOUNDED, |(_, b)| b.clone());
        }
        let Some(Unit::Fn(n)) = self.checking else {
            return Bound::UNBOUNDED;
        };
        let env = (self.idx.fn_decl(n).into_iter())
            .flat_map(|f| &f.params)
            .find(|p| p.name == g)
            .and_then(|p| match &p.ty {
                Ty::Fn(ft) => ft.limit.as_ref(),
                _ => None,
            })
            .map_or(Bound::UNBOUNDED, |e| self.idx.resolve_bound(e));
        match self.idx.fn_bound(n) {
            Some(own) => env.meet(own),
            None => env,
        }
    }

    /// `within B { … }`, written `written`, whose block has effect `eff`, checked as a call of a
    /// local function bounded by `B` (R-Residual, R-BoundSupply, R-GroundCharge): its residual
    /// and its edges are admitted by `B`, each capability from outside the block it uses has a
    /// clause row within `B`, and each callback parameter it runs fits `B`. The block destroys
    /// values of this code's type parameters `destroyed`, whose glue it runs, charged where this
    /// code is instantiated (R-NoAmbient clause 3): out of view, as at a bounded callee's call
    /// (`bound_destroyed_args`).
    pub(super) fn within_check(
        &mut self,
        (ctx, flow): (&Ctx, &Flow),
        written: &BoundExpr,
        (eff, destroyed): (&Eff, &BTreeSet<String>),
        span: Span,
    ) {
        let bound = self.idx.resolve_bound(written);
        let a = written.to_string();
        let what = format!("this block runs within `{a}`");
        let note = || {
            vec![Note {
                span,
                msg: format!("the block runs within `{a}` here"),
                surface: None,
            }]
        };
        for atom in self.row_outside(&eff.names(), &bound) {
            let msg =
                format!("the residual row of this block contains `{atom}`, which `{a}` excludes");
            let at = eff.site_of(&atom).unwrap_or(span);
            if atom == Atom::Ground(GroundAtom::Diverge) {
                self.err_blamed(Rule::Residual, at, msg, note(), vec![eff.diverge_why()]);
            } else {
                let rule = self.ground_rule(&atom, at);
                self.err_noted(rule, at, msg, note());
            }
        }
        for x in eff.beyond(bound.edges) {
            let at = x.at.unwrap_or(span);
            let notes = self.way(&x, Some(at)).into_iter().chain(note()).collect();
            let msg = x.against("this block");
            self.err_blamed(Rule::Residual, at, msg, notes, vec![x.why]);
        }
        // A capability from outside it uses, and one it runs as the backing of an owner from
        // outside (an allocation through it, a `gen_new`, a callee entering it: `eff.backs`),
        // whose atom it never charges: the backing is in view, its row charged where the owner
        // was made (R-Owner clause 7), but its clauses run inside the block.
        let (what, a) = (what.as_str(), a.as_str());
        let mut held: Vec<Held> = (ctx.scoped_caps())
            .filter_map(|(name, c)| Some((name, c, eff.runs(c.uid)?)))
            .map(|(name, c, run)| {
                let how = match run {
                    Run::Uncharged => "runs as an owner's backing",
                    Run::Charged | Run::OwnerUse => "uses",
                };
                Held::Cap(Handed {
                    sig: &c.sig,
                    run,
                    charge: c.sig.atom(),
                    why: Some(c.cause(Narrowing::Row(bound_row(&bound)))),
                    say: Box::new(move |bad, _| {
                        format!(
                            "{what}, but the `{}` capability `{name}` it {how} has clause row {{{}}}, not within `{a}`",
                            c.sig.key(),
                            atom_list(bad)
                        )
                    }),
                })
            })
            .collect();
        // What it runs that this code was handed and does not see: nothing bounds it unless
        // this code is bounded within `B` (clause 4).
        if let Some(runs) = self.unseen_run(ctx, flow, &eff.backs) {
            held.push(Held::Unseen(format!(
                "{what}, but it runs {runs} this code was handed, which it does not see and nothing here holds within `{a}`: write `within {a}` on this function"
            ), ChargedBy::Extent));
        }
        let glue = (destroyed.iter()).filter(|n| self.needs_drop(&Ty::Param((*n).clone())));
        held.extend(glue.map(|n| Held::Unseen(format!(
            "{what}, but it destroys values of `{n}`, whose drop glue the code instantiating this one charges, which nothing here holds within `{a}`: write `within {a}` on this function"
        ), ChargedBy::Instantiator)));
        self.enter_extent(&Extent::bounded(&bound, span, &note), held);
        let passed: Vec<String> = eff.calls.iter().cloned().collect();
        self.callbacks_within(ctx, passed, (what, a, &bound, Rule::Residual), span);
    }

    /// R-BoundSupply at a call of `callee`, bounded by `a` (resolved, `allowed`): every
    /// capability the call hands it has its clause row within the bound. Those are the ones
    /// supplied for its declared row (`got`), each also within the row its parameter's bound
    /// holds (`got.2`, the callee's published bounds: declared, or narrowed by inference where
    /// its body hands the parameter to a stricter extent), and what the value arguments the
    /// callee enters or destroys (`entered`) carry (clause 2, `carried`): the backings of the
    /// owners they are, hold or borrow, each held by itself (`enter_extent`), as the callee's
    /// use of an owner out of view charges it (`Run::OwnerUse`). (A closure argument is an
    /// extent of its own, held by `closure_extent`.) One this code cannot see, carried by an
    /// argument or by a supplied instance's state, is admitted only when this code is itself
    /// bounded within the bound (clause 4).
    fn bound_supply(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (callee, a, allowed): (&str, &str, &Bound),
        (entered, parts, got): (&[(usize, ChargedBy)], ArgParts, SuppliedCaps),
        span: Span,
    ) {
        // The row a parameter's bound holds is within `B`'s (`start_bounds`), and narrower
        // where it was declared or inferred so: an atom `B` admits that it does not is missed
        // here, an atom `B` excludes by the extent's own admission below. Narrowing the supplied
        // capability's own bound to that row meets it (R-BoundSupply clause 6).
        for ((p, c), b) in got.0.iter().zip(got.1).zip(got.2) {
            let row = &b.assumed().row;
            if !self.row_outside([&param_atom(p, c)], allowed).is_empty() {
                continue;
            }
            let bad: Vec<Atom> = (c.sig.row.iter())
                .filter(|x| !row.iter().any(|r| r.admits(x)))
                .filter(|x| self.row_outside([*x], allowed).is_empty())
                .cloned()
                .collect();
            if bad.is_empty() {
                continue;
            }
            let msg = format!(
                "`{callee}` runs within `{a}`, and its parameter `{}` within row {{{}}}, but the `{}` capability supplied for it has clause row {{{}}}; {{{}}} is not within that row",
                p.name,
                atom_list(row),
                c.sig.key(),
                atom_list(&c.sig.row),
                atom_list(&bad)
            );
            let blame = vec![c.cause(Narrowing::Row(row.clone()))];
            self.err_blamed(Rule::BoundSupply, span, msg, Vec::new(), blame);
        }
        let mut held: Vec<Held> = (got.0.iter().zip(got.1))
            .map(|(p, c)| Held::Cap(Handed {
                sig: &c.sig,
                run: Run::Charged,
                charge: param_atom(p, c),
                why: Some(c.cause(Narrowing::Row(bound_row(allowed)))),
                say: Box::new(move |bad, _| {
                    format!(
                        "`{callee}` runs within `{a}`, but the `{}` capability supplied for `{}` has clause row {{{}}}; {{{}}} is not within `{a}`",
                        c.sig.key(),
                        p.name,
                        atom_list(&c.sig.row),
                        atom_list(bad)
                    )
                }),
            }))
            .collect();
        let (closures, _, per_arg) = parts;
        let mut carried: Vec<(usize, &CapInfo, Run)> = Vec::new();
        let mut unseen: Vec<(String, ChargedBy)> = Vec::new();
        // A value argument brings its owners' backings only where the callee runs them: enters
        // the backing (R-Owner clauses 7, 9), which its summary says (`enters_backings`). The
        // callee charges that use as an owner's out of view where it sees the owner
        // (`ChargedBy::Extent`); where it sees a type parameter, nothing in it does, and the
        // backing is held here whatever `B`'s names admit (`ChargedBy::Instantiator`).
        for &(i, by) in entered {
            let Some(o) = per_arg.get(i) else { continue };
            if closures.get(i).is_some_and(Option::is_some) {
                continue;
            }
            let arg = self.carried(ctx, flow, o);
            if arg.brought() {
                unseen.push((format!("argument {}", i + 1), by));
            }
            let run = match by {
                ChargedBy::Extent => Run::OwnerUse,
                ChargedBy::Instantiator => Run::Uncharged,
            };
            carried.extend(arg.known.into_iter().map(|c| (i, c, run)));
        }
        // A supplied instance whose state holds an owner handed to this code (a stand-in among
        // its backings) carries a backing this code does not see.
        for (p, c) in got.0.iter().zip(got.1) {
            if c.backs.iter().any(|&u| ctx.is_stand_in(u)) {
                unseen.push((
                    format!("the capability supplied for `{}`", p.name),
                    ChargedBy::Extent,
                ));
            }
        }
        held.extend(carried.into_iter().map(|(i, c, run)| Held::Cap(Handed {
            sig: &c.sig,
            run,
            charge: c.sig.atom(),
            why: Some(c.cause(Narrowing::Row(bound_row(allowed)))),
            say: Box::new(move |bad, own| {
                let (what, verb) = if own {
                    ("which it runs as an owner's backing, charging nothing for it here: its atom and clause row", "are")
                } else {
                    ("whose clause row", "is")
                };
                format!(
                    "`{callee}` runs within `{a}`, but argument {} carries the `{}` capability, {what} {{{}}} {verb} not within `{a}`",
                    i + 1,
                    c.sig.key(),
                    atom_list(bad)
                )
            }),
        })));
        held.extend(unseen.into_iter().map(|(what, by)| Held::Unseen(format!(
            "`{callee}` runs within `{a}`, but {what} brings {OWNER_UNSEEN} this code does not see, which nothing here holds within `{a}`: write `within {a}` on this function"
        ), by)));
        self.enter_extent(&Extent::bounded(allowed, span, &Vec::new), held);
    }

    /// R-BoundSupply at a call of `callee`, bounded by `a` (resolved, `allowed`), for the type
    /// arguments `targs` of the parameters it destroys values of (`destroys`): their glue runs
    /// inside the callee, though what it reaches with no capability is charged here (R-NoAmbient
    /// clause 3), so each one carries its glue (clause 2), whose ambient atoms are within the
    /// bound. A type parameter of this code among them brings glue its own instantiating code
    /// charges, out of view here: admitted only where this code is bounded within the bound
    /// (clause 4).
    fn bound_destroyed_args(
        &mut self,
        (callee, a, allowed): (&str, &str, &Bound),
        (tparams, targs): (&[TypeParam], &[Ty]),
        destroys: &BTreeSet<String>,
        span: Span,
    ) {
        let mut unseen = Vec::new();
        for (tp, t) in TypeParam::types(tparams).zip(targs) {
            if !destroys.contains(&tp.name) {
                continue;
            }
            let mut glue = Eff::default();
            glue.charge_reach(&self.glue_reach(t), OUTER);
            let bad = self.row_outside(&glue.names(), allowed);
            if !bad.is_empty() {
                let msg = format!(
                    "`{callee}` runs within `{a}`, but it destroys values of `{}`, here `{t}`, whose drop glue does {{{}}} with no capability, not within `{a}`",
                    tp.name,
                    atom_list(&bad)
                );
                self.err(Rule::BoundSupply, span, msg);
            }
            let mut mine = Vec::new();
            ty_params(&self.reflect.owners(t), &mut mine);
            mine.retain(|n| self.needs_drop(&Ty::Param(n.clone())));
            unseen.extend(mine.into_iter().map(|n| Held::Unseen(format!(
                "`{callee}` runs within `{a}`, but it destroys values of `{}`, here of `{n}`, whose drop glue the code instantiating this one charges, which nothing here holds within `{a}`: write `within {a}` on this function",
                tp.name
            ), ChargedBy::Instantiator)));
        }
        self.enter_extent(&Extent::bounded(allowed, span, &Vec::new), unseen);
    }

    /// A call of function or extern `callee`, which its summary describes, instantiated with
    /// the capabilities, type arguments and regions this call supplies.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_fn_call(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (callee, site): (&str, Option<ExprId>),
        targs: &[(Ty, Span)],
        caps: &[CapArg],
        args: &[Expr],
        span: Span,
        expected: Option<&Ty>,
    ) -> ExprInfo {
        let what = format!("`{callee}`");
        let Some(f) = self.idx.callee(callee) else {
            // The byte built-ins one type for `u8`s retired (decision 14974), each with its
            // rewrite.
            let retired = match callee {
                "bytes_new" => Some(true),
                "slice_bytes" | "slice_bytes_mut" => Some(false),
                _ => None,
            };
            if let (Some(repeat), [a]) = (retired, args) {
                let msg = format!(
                    "`{callee}` is retired: Core W's bytes are `Array[n] u8` and `Slice u8`"
                );
                let rewrite = Rewrite::Retired {
                    call: span,
                    arg: a.span,
                    repeat,
                };
                self.err_rewrite(Rule::Name, span, msg, rewrite);
                return ExprInfo::of(Ty::Error);
            }
            self.err(Rule::Name, span, format!("unknown function `{callee}`"));
            return ExprInfo::of(Ty::Error);
        };
        if f.is_unsafe && ctx.unsafe_depth == 0 {
            let msg = format!(
                "`{callee}` is an `unsafe fn`, which asks something of its caller that no rule checks: call it inside `unsafe {{ … }}`, whose author answers for it"
            );
            self.err(Rule::UnsafeScope, span, msg);
        }
        let Some(got) = self.resolve_caps(ctx, flow, caps) else {
            return ExprInfo::of(Ty::Error);
        };
        let summary = self.callee_summary(f, span);
        // Destroying the callee's type parameter destroys what this code instantiates it with.
        let s = &summary;
        let (tps, destroys) = ((f.tparams, targs), (&s.destroys, &s.destroys));
        let (checked_targs, sub, instances, ok) =
            self.instantiate(ctx, &what, tps, (f.caps, &got), destroys, span);
        let pool_glue = std::mem::take(ctx.pool_glue.get_mut());
        // Arguments are typed first; R-Home then fixes the ambient region of this call.
        let facts::Met {
            seen: named,
            answered,
        } = facts::met_tparams(&self.idx, &f);
        // Whether behind a parameter declared as a borrow lies a value of a type parameter that
        // code typed at the instantiation sees (`met_tparams`) and that here leads to a mutex
        // whose payload holds an `&mut`: that code may lock it and write through that, which the
        // callee, lending a mere `&T`, cannot say (R-Footprint clause 5).
        let (pts, ret_sub, hides) = {
            let sub = SubstIndex::new(&sub);
            let pts: Vec<Ty> = f.params.iter().map(|p| p.ty.subst_indexed(&sub)).collect();
            let hides: Vec<bool> = (f.params.iter())
                .map(|p| {
                    let mut seen = Vec::new();
                    if matches!(p.ty, Ty::Borrow(..)) {
                        super::tywalk::ty_params(&p.ty, &mut seen);
                        seen.retain(|t| named.contains(t));
                    }
                    (seen.into_iter()).any(|t| {
                        let given = Ty::Param(t).subst_indexed(&sub);
                        self.locks_mut(&Ty::Borrow(Mutability::Shared, Box::new(given), None))
                    })
                })
                .collect();
            (pts, f.ret.subst_indexed(&sub), hides)
        };
        let cn: Vec<usize> = got.iter().filter_map(|c| c.node).collect();
        // What the callee writes through each argument (R-Footprint): a parameter its summary
        // leaves out writes nothing, but one declared at a type parameter that code typed at
        // the instantiation sees (`met_tparams`) is handed to that code, which may write
        // through it and change a shape behind it however this call instantiates it.
        // One the callee may hand back (`hands_back`) writes everything: what it is given
        // leaves the call in a value this code holds, as a copy of an `&mut` does.
        let unseen = |i: usize| {
            (f.params.get(i)).is_some_and(|p| {
                matches!(p.ty, Ty::Borrow(Mutability::Mut, ..)) || self.opaque(&p.ty, &named)
            })
        };
        let back: Vec<bool> = (0..pts.len())
            .map(|i| !summary.writes.contains_key(&i) && self.hands_back(&f, &named, i))
            .collect();
        let foots: Vec<&Footprint> = (0..pts.len())
            .map(|i| match summary.writes.get(&i) {
                _ if hides[i] => &Footprint::All,
                Some(w) => w,
                None if !back[i] && unseen(i) => Footprint::NONE,
                None => &Footprint::All,
            })
            .collect();
        // What it writes under the lock of a mutex it is lent, its summary says too. One it is
        // blind to it locks nowhere, and hands back at most: whoever locks that writes.
        let locks = |i: usize| {
            (f.params.get(i)).is_some_and(|p| {
                matches!(p.ty, Ty::Borrow(Mutability::Shared, ..))
                    && (self.locks_mut(&p.ty) || unseen(i))
            })
        };
        let loan_foots: Vec<&Footprint> = (0..pts.len())
            .map(
                |i| match !hides[i] && !summary.writes.contains_key(&i) && locks(i) {
                    true => Footprint::NONE,
                    false => foots[i],
                },
            )
            .collect();
        // One declared as a shared borrow it only reads, but where its type lets it write unsaid;
        // what a type parameter hides there, `hides` says, here or where this code's own is given.
        let reads: Vec<bool> = (0..pts.len())
            .map(|i| {
                !hides[i]
                    && !summary.writes.contains_key(&i)
                    && (f.params.get(i)).is_some_and(|p| {
                        matches!(p.ty, Ty::Borrow(Mutability::Shared, ..))
                            && !(self.idx).writes_untold(&facts::erase_params_but(&p.ty, &[]))
                    })
            })
            .collect();
        let keeps: Vec<bool> = (0..pts.len())
            .map(|i| !summary.moves.contains(&i) && unseen(i))
            .collect();
        let transient = self
            .transient_mut_arg((f.params, &pts), (&ret_sub, f.ret, &answered), args)
            .map(|a| a.id);
        let outs = self.out_args(ctx, &f, args);
        for (i, a) in args.iter().enumerate() {
            // An explicit view still lends its operand; only the callee chooses what to write.
            let operand = loans::reserved_operand(a);
            let footed = matches!(
                operand.kind,
                ExprKind::Borrow(Mutability::Mut, _)
                    | ExprKind::Var(_)
                    | ExprKind::Field(..)
                    | ExprKind::ReflectField(..)
                    | ExprKind::Deref(..)
            );
            let out = outs.iter().any(|&(e, _)| e == a.id);
            if footed || out || transient == Some(a.id) {
                let u = ctx.call_args.entry(operand.id).or_default();
                u.footed |= footed;
                u.out |= out;
                u.transient |= transient == Some(a.id);
                u.handed_back |= footed && back.get(i).is_some_and(|&b| b);
            }
        }
        // A method's receiver is named as such in reports (`arg_name`), and where the call is
        // written `x.m(…)`, the borrows lending it by that call (`Receiver`).
        if let (Some(a), Some(p)) = (args.first(), f.params.first())
            && p.name == crate::syntax::SELF_PARAM
        {
            ctx.call_args.entry(a.id).or_default().receiver = true;
            if (a.span.file, a.span.item, a.span.lo) == (span.file, span.item, span.lo)
                && a.span.hi < span.hi
            {
                let recv = Receiver {
                    call: span,
                    recv: a.span,
                };
                for id in loans::receiver_spine(a) {
                    self.receivers.insert(id, recv);
                }
            }
        }
        // The callee's declared entry and result facts (R-EntryFact, R-EnsureFact).
        let requires = f.requires;
        let promises = !f.ensures.is_empty();
        // The facts where the arguments after the last one whose evaluation may write begin
        // are judged (R-EntryFact clause 3): those arguments stand for their terms there, as
        // after `let` statements binding the earlier ones, and nothing writes through an `&mut`
        // one, whose lending (R-OverflowFact clause 10) forgets its place, before the callee
        // starts.
        let settle = !requires.is_empty();
        // The regions the capabilities fix, which an argument is expected at (R-Home clauses 8,
        // 10), and the region parameters, which an argument is never expected at by their names.
        let rparams: Vec<String> = (f.tparams.iter())
            .filter(|tp| tp.bound.sort == ParamSort::Region)
            .map(|tp| tp.name.clone())
            .collect();
        let pairs = self.cap_slot_pairs(f.caps, &got);
        // What the expected result type has at each slot, which an argument nothing else fixes
        // is expected at (`deferred_expected`) and a region parameter only the result names
        // takes (R-Home clause 8).
        let mut wanted = Vec::new();
        if let Some(e) = expected {
            let carries = |e: &str| self.idx.carries_region(e);
            region_pairs(f.ret, e, (&carries, self.ambient_reg()), &mut wanted);
        }
        let apart: Vec<bool> = (f.params.iter().zip(&summary.callbacks))
            .map(|(p, cb)| {
                let makes = |c: &CallbackSummary| c.given.iter().any(|(_, by)| by.is_none());
                (cb.as_ref()).is_some_and(|c| self.runs_apart(&p.ty, false, makes(c)))
            })
            .collect();
        let seed = Seed {
            signature: true,
            pairs: &pairs,
            rparams: &rparams,
            wanted: &wanted,
            settle,
            ensures: promises,
            perform: None,
            apart: &apart,
            lockless: false,
            stored: (!self.idx.carries_borrow(f.ret)).then_some(&summary.gains),
        };
        let mut a = self.check_args_footed(
            ctx,
            flow,
            (&pts, &loan_foots, &keeps),
            (ArgTypes::Deferred, seed),
            args,
            span,
            &what,
            &cn,
        );
        let entry = a.settled.take();
        // R-Store write-back: the callee's code is abstract in its own type parameters no code
        // other than its own sees (`opaque`, `met_tparams`), so it writes through no value of
        // one, as through no value of a `copy` one, and hands one to no op or callback. It may
        // still store such a value whole where its parameter's type reaches storage of that
        // type through an `&mut` or a `Mutex` payload, which then holds what the call hands,
        // and an op it hands values of one to that declares a `keep` parameter may store into
        // a `Mutex` payload behind an `&` of one (`kept_tparams`).
        let kept = facts::kept_tparams(&self.idx, f.caps, f.tparams);
        let bounds = facts::opaque_bounds(f.tparams, &named, &kept);
        let by_name = (bounds.len() > 8).then(|| TParams::positions(&bounds));
        let opaque = match &by_name {
            Some(m) => TParams::indexed(&bounds, m),
            None => (&bounds[..]).into(),
        };
        for (h, p) in a.holders.iter_mut().zip(f.params) {
            if !self.idx.has_mut_borrow_with(&p.ty, opaque) {
                h.clear();
            }
        }
        // The callee is handed what each argument reaches here, before what it may store
        // through them, and what each supplied instance's state reaches at the parts of its
        // effect instance it hands values through (R-Spawn clause 15).
        let mut cap_pts: Vec<Ty> = Vec::new();
        let handed = if summary.puts.is_empty() {
            Vec::new()
        } else {
            let mut handed = self.hidden_regions(ctx, flow, &a);
            // A parameter's type as the call hands it: every type parameter it names fixed.
            let at = |i: usize| {
                let p = &f.params.get(i)?.ty;
                let mut named = Vec::new();
                super::tywalk::ty_params(p, &mut named);
                (named.iter())
                    .all(|n| sub.iter().any(|(m, _)| m == n))
                    .then(|| p.subst_ty(&sub))
            };
            self.pair_hidden(ctx, flow, &a, &at, &mut handed);
            for (p, c) in f.caps.iter().zip(&got) {
                let reach = self.cap_reach(ctx, flow, c, &NO_NODES);
                if reach.is_empty() {
                    continue;
                }
                let mut parts = Vec::new();
                let args = self.cap_param_args(p, &[]);
                self.cap_positions((&p.effect, &args), f.tparams.into(), true, &mut parts);
                self.run_positions((&p.effect, &args), &mut parts);
                handed.extend(parts.iter().map(|_| reach.clone()));
                cap_pts.extend(parts);
            }
            handed
        };
        // What the result may hold of what the arguments reach is read before the callee's
        // stores through them land, at the call (R-Escape clause 1): a store hands an `&mut`
        // holder only what the arguments reach here and the owners of their regions, which the
        // result gains only where it may hide them (`hides`, below). A result that holds
        // borrows only through the callee's type parameters is a value the callee was given or
        // read out of what it was given, so it reaches what an argument's storage holds, and that
        // storage only where the body stored a borrow of it in such a value or had one of code it
        // lent it to (`returned`, R-Store clause 19). Nor does what that storage holds borrow the
        // storage itself: the `&mut` the caller took of it ended every such loan (R-Loan,
        // *Exclusivity*), so `buf_pop(v)` of a parameter `v: &mut Buf<T>` holds nothing of `*v`.
        let generic_ret = self.idx.carries_borrow(f.ret) && !self.borrows_concretely(f.ret);
        let at_call = match f.ret.declared_borrow() {
            Some(_) => BTreeSet::new(),
            None if generic_ret => {
                let mut held = BTreeSet::new();
                for (j, (p, o)) in f.params.iter().zip(&a.origins).enumerate() {
                    // One it holds is held only where the result's type here may borrow into it.
                    let returned = summary.returned.contains(&j)
                        && !matches!(&pts[j], Ty::Borrow(_, t, _) if !self.may_borrow_lent(&ret_sub, t));
                    match self.lends(&p.ty) && !returned {
                        true => held.extend(ctx.contents(flow, o)),
                        false => held.extend(o.iter().copied()),
                    }
                }
                ctx.reach_handed(flow, &held)
            }
            None => self.pointed_at(ctx, flow, &ret_sub, (&pts, &a.origins)),
        };
        a.locks = got
            .iter()
            .any(|c| RootEffect::from_name(&c.sig.effect).is_none_or(|r| r == RootEffect::Lock));
        a.gains.clone_from(&summary.gains);
        if ctx.self_ty.is_some() {
            for i in &summary.unstored {
                a.gains.entry(*i).and_modify(|from| _ = from.remove(i));
            }
        }
        // It stores there none of the borrows its parameters are, where it can only move values;
        // one it is handed as a type parameter's value (`v: V`, `V = &Int`) moves whole.
        let marked =
            |o: &BTreeSet<usize>| (o.iter()).any(|&x| ctx.locals[x].kind == LocalKind::Lent);
        // What it answers may be one all the same.
        let mut brought = None;
        if a.origins.iter().any(marked) && self.stores_values_only(&f) {
            brought = Some(a.origins.clone());
            for (o, _) in (a.origins.iter_mut().zip(f.params)).filter(|(_, p)| self.lends(&p.ty)) {
                *o = self.past_borrow(ctx, flow, o);
            }
        }
        self.cross_args(ctx, flow, &a, &got, span);
        let Args {
            mut eff,
            tys,
            closures,
            origins: per_arg,
            holders,
            lent: arg_lent,
            ..
        } = a;
        let sub = fill_brand_holes(sub, f.params, &tys);
        let subx = SubstIndex::new(&sub);
        // A slot the callee names by its parameter is the caller's own when the argument is a
        // parameter of the caller holding its entry value (R-Footprint clause 6).
        let slot_of = |k: usize| {
            let (index, name) = ctx.fixed_params.get(&ctx.var_local(args.get(k)?)?)?;
            Some(Step::Slot(*index, name.clone()))
        };
        let handed_foots: Vec<Footprint> = (0..args.len())
            .map(|i| match foots.get(i) {
                Some(_) if reads[i] => Footprint::NONE.clone(),
                Some(f) => f.at_call(slot_of),
                None => Footprint::All,
            })
            .collect();
        for (i, ((a, t), o)) in args.iter().zip(&tys).zip(&per_arg).enumerate() {
            // Through an `&mut` a closure only reads through, whoever runs it writes nothing.
            let read = (closures.get(i).and_then(Option::as_ref)).map(|c| &c.read_only);
            let o = match read.filter(|r| !r.is_disjoint(o)) {
                Some(r) => &(o - r),
                None => o,
            };
            self.note_handed(
                ctx,
                flow,
                (loans::reserved_operand(a), t, o),
                &handed_foots[i],
            );
        }
        let lends = (f.ret.declared_origins()).is_some_and(|d| d.iter().any(|p| p.range.is_some()));
        let inert = lends && args.iter().all(|a| self.inert(ctx, a));
        if let Some((before, ghosts, from)) = entry {
            let params: Vec<&str> = f.params.iter().map(|p| p.name.as_str()).collect();
            let after = std::mem::replace(&mut flow.facts, before);
            // What the later arguments' evaluation proved of values no code changes (a call's
            // result its result facts bound, R-EnsureFact clause 3) holds where they began too.
            flow.facts.meet_ghosts(&after, ghosts);
            let site = (f.name, &params[..], requires);
            self.check_entry_facts(ctx, flow, site, (args, from), span);
            flow.facts = after;
        }
        // The callee's result facts over the arguments' values at its entry (R-EnsureFact
        // clause 3), read before what it writes is forgotten.
        let promise = self.fn_promise(&f);
        let ensured = self.ensured_at_call(ctx, flow, &promise, (args, &a.lens));
        // A value the callee sees only at its own type parameters (`opaque`) is written by
        // nothing it runs but the glue destroying it.
        let opaque: Vec<bool> = (tys.iter().enumerate())
            .map(|(i, t)| {
                closures.get(i).is_some_and(Option::is_none)
                    && (f.params.get(i)).is_some_and(|p| self.opaque(&p.ty, &named))
                    && self.drop_row(t).puts.is_empty()
            })
            .collect();
        // A write behind a type parameter instantiated with handle-free storage writes nothing,
        // and an allocation changes no value a handle reaches; any other is region storage
        // written through handles, an unknown write.
        let writes = (summary.puts.iter()).any(|g| match g {
            Storage::Param(t) => !self.param_storage(&sub, t).is_empty(),
            Storage::Region(_) => true,
            Storage::Allocator(_) => false,
        });
        let call = ((&cn[..], writes), (args, &tys[..]));
        self.forget_call(ctx, flow, call, (&closures, &per_arg), (&foots, &opaque));
        // The callee allocates through, releases or destroys the owners some arguments are,
        // hold or borrow, entering the backings they bring (`enters_backings`, R-Owner clause 9;
        // a parameter whose declared type names a type parameter among them where the body
        // destroys or hands it to code it does not see); and it destroys values of its type
        // parameters (`destroys`): an argument whose declared type names one this call
        // instantiates with a type that may hold an owner (one of this code's type parameters
        // included) may be destroyed there, entering the backings it brings (decisions 715,
        // 11387). It writes what they write (decision 16578).
        let targs: Vec<(&str, &Ty)> = match &checked_targs {
            Some(ts) => (TypeParam::types(f.tparams).map(|tp| tp.name.as_str()))
                .zip(ts)
                .collect(),
            None => Vec::new(),
        };
        let destroyed = (0..pts.len()).filter(|&i| {
            !summary.enters_backings.contains(&i)
                && self.idx.may_carry(&pts[i])
                && self.destroys_carried(&f.params[i].ty, &summary.destroys, &targs)
        });
        let entered: Vec<usize> = (summary.enters_backings.iter().copied())
            .chain(destroyed)
            .collect();
        let parts = (&closures[..], &tys[..], &per_arg[..]);
        self.arg_backings_write(ctx, flow, &entered, parts, span);
        for a in args {
            ctx.call_args.remove(&a.id);
            let operand = loans::reserved_operand(a);
            if operand.id != a.id {
                ctx.call_args.remove(&operand.id);
            }
        }
        // The callee's code borrows no part inside a value of its closed type parameters
        // (R-ShapeStable clause 12), so its result ties an argument's shapes only where its
        // declared types, with those parameters closed, may borrow into them too (clause 10).
        // The instantiation decides only whether a parameter's type holds no borrow, in this
        // code's view of its own type parameters.
        let borrow_free =
            |tp: &TypeParam| (sub.iter()).any(|(n, t)| *n == tp.name && !self.carries_borrow(t));
        let closed = self.idx.closed_params(f.tparams, f.caps, borrow_free);
        let tie_under = |i: usize, closed: &[&str]| match f.params.get(i).map(|p| &p.ty) {
            Some(Ty::Borrow(_, d, _)) => self.idx.may_borrow_into_shape(f.ret, d, closed),
            _ => true,
        };
        let declared_tie: Vec<bool> = (0..args.len()).map(|i| tie_under(i, &closed)).collect();
        // Parameters only another's `canon` bound opens: a tie they alone make is noted at the
        // loss it causes, naming the op that lends (R-ShapeStable clause 12).
        let lenders = self.idx.lent_params(f.tparams, f.caps, borrow_free);
        let unlent: Vec<&str> = (closed.iter().copied())
            .chain(lenders.iter().map(|&(n, _)| n))
            .collect();
        let tie_notes: Vec<Option<(Span, String)>> = (0..args.len())
            .map(|i| {
                let pty = &f.params.get(i)?.ty;
                let &(tp, l) = lenders.iter().find(|(tp, _)| mentions(pty, tp))?;
                (declared_tie[i] && !tie_under(i, &unlent)).then(|| {
                    let note = format!(
                        "`{callee}`'s result may borrow inside a `{tp}` of this argument: `{}`'s \
                         `canon` bound has `{}` lend its argument `{}`, which names `{tp}` \
                         (R-ShapeStable clause 12); use the result before that storage \
                         changes, or call `{callee}` again after",
                        l.param, l.op, l.arg
                    );
                    (args[i].span, note)
                })
            })
            .collect();
        let mut lent_loan = None;
        let brought = brought.as_ref().unwrap_or(&per_arg);
        let mut origins: BTreeSet<usize> = match f.ret.declared_borrow() {
            Some((mutability, _, declared)) => {
                let mut set = BTreeSet::new();
                for (path, i, arg, ao) in declared_args(declared, f.params, args, brought) {
                    let held = self.lends_held_only(&ret_sub, pts.get(i), Some(path));
                    let at = (arg, tys.get(i));
                    // A range is its elements' node, which has the argument's loans apart.
                    let ranged = path.range.is_some();
                    let mut deps =
                        self.eval_sig_origin_path(ctx, flow, path, at, (ao, held, ranged));
                    // A borrow into a shape the argument reaches (an element, a payload, one
                    // behind a borrow the storage holds) ends where this code changes that shape
                    // (R-ShapeStable clause 7), if the result's type can hold one (clause 10).
                    if let Some(Ty::Borrow(_, pointee, _)) = pts.get(i)
                        && (self.idx.holds_variant(pointee) || self.idx.carries_borrow(pointee))
                        && self.idx.may_borrow_into_shape(&ret_sub, pointee, &[])
                        && declared_tie[i]
                    {
                        let own =
                            (arg_lent.get(i).cloned().flatten()).unwrap_or_else(|| ao.clone());
                        let shape = self.shape_lent(ctx, flow, &ret_sub, &own);
                        ctx.nodes.note_lent_tie(&shape, &tie_notes[i]);
                        deps.extend(shape);
                    }
                    // Elements `lo..hi` of it stand apart from the rest (R-Disjoint). A shared
                    // range of what has no origins, a static's (W-Const clause 7), has none.
                    let free = mutability == Mutability::Shared && ao.is_empty() && deps.is_empty();
                    // Nor has one past a borrow or a handle a field holds: its bounds count from
                    // wherever that points, so the result borrows all that is reached there.
                    let past = path.path.len() > 1
                        && (f.params.get(i))
                            .is_none_or(|p| self.fields_within(&p.ty, &path.path[1..]).is_empty());
                    let lends = ranged && !free && !past;
                    let lent = lends.then_some(path).and_then(|path| {
                        // They lie in the storage the argument points to, not in what that
                        // holds borrows of, at the place its own loans say.
                        let mut of: BTreeSet<usize> = match arg_lent.get(i) {
                            Some(Some(own)) => (own.iter().copied())
                                .chain(ctx.own_loans(flow, ao))
                                .collect(),
                            _ => ao.clone(),
                        };
                        // Of several it may be, they lie where one of their type can.
                        let several = of.iter().filter(|x| ctx.stood_ty(**x).is_some()).nth(1);
                        if several.is_some()
                            && let Some((_, Ty::Slice(t), _)) = ret_sub.declared_borrow()
                        {
                            let stores =
                                |x: &usize| (ctx.stood_ty(*x)).map(|s| self.idx.may_store(s, t));
                            if of.iter().any(|x| stores(x) == Some(true)) {
                                of.retain(|x| stores(x) != Some(false));
                            }
                        }
                        // The marks of the borrow go with the result, below: code that only moves
                        // values out of the elements leaves them (`past_borrow`).
                        let mut held = deps.clone();
                        held.retain(|&x| ctx.locals[x].kind != LocalKind::Lent);
                        let parts = (of, held);
                        // The node stands for the elements: the storage behind the result's
                        // declared borrow.
                        let ty = (ret_sub.declared_borrow())
                            .map_or_else(|| ret_sub.clone(), |(_, t, _)| t.clone());
                        let call = (&f, args, inert);
                        self.lend_elements(ctx, flow, call, path, parts, ty, span)
                    });
                    match lent {
                        Some(e) => {
                            set.insert(e);
                            set.extend(
                                ao.iter()
                                    .filter(|&&x| ctx.locals[x].kind == LocalKind::Lent),
                            );
                            let excl = mutability == Mutability::Mut;
                            let shown: Vec<String> = args.iter().map(print::expr).collect();
                            let elaborated = format!("{callee}({})", shown.join(", "));
                            let what = crate::syntax::written(span, &elaborated);
                            let l = self.element_loan(ctx, flow, e, excl, what, span);
                            lent_loan = l;
                            set.extend(l);
                        }
                        None => {
                            if ranged && !held {
                                deps.extend(self.eval_sig_origin_path(
                                    ctx,
                                    flow,
                                    path,
                                    at,
                                    (ao, false, false),
                                ));
                            }
                            set.extend(deps);
                        }
                    }
                }
                set
            }
            None if generic_ret => at_call,
            // The callee reads through the borrows it is given as they are here: the result
            // may hold anything they reach now, not only what they reach where it is used
            // (R-Escape clause 1; a borrow local they borrow may be re-pointed after the call).
            // Declaring no origins, it may borrow into the shape any argument points to where
            // its type can (clause 10), so it ends where this code changes one (R-ShapeStable
            // clause 7).
            None => {
                let mut set = at_call;
                if self.idx.carries_borrow(f.ret) {
                    for (i, ao) in per_arg.iter().enumerate() {
                        let Some(Ty::Borrow(_, pointee, _)) = pts.get(i) else {
                            continue;
                        };
                        if (!self.idx.holds_variant(pointee) && !self.idx.carries_borrow(pointee))
                            || !self.idx.may_borrow_into_shape(&ret_sub, pointee, &[])
                            || !declared_tie[i]
                        {
                            continue;
                        }
                        let own =
                            (arg_lent.get(i).cloned().flatten()).unwrap_or_else(|| ao.clone());
                        let shape = self.shape_lent(ctx, flow, &ret_sub, &own);
                        ctx.nodes.note_lent_tie(&shape, &tie_notes[i]);
                        set.extend(shape);
                    }
                }
                set
            }
        };
        // The arguments may have ended what a capability argument depends on (R-Owner).
        self.recheck_caps(ctx, flow, caps, &got);
        // R-Home: the call instantiates the callee's regions. One named by an owner parameter
        // is the region of the argument passed for it, whatever either is called; the ambient
        // `_` is fixed by the first capability or argument with a region where `_` is written.
        // Each slot keeps what fixed it.
        let mut inst = RegionInst::default();
        // Whether the callee names the region of its `i`th parameter `r` other than by that
        // parameter: in its result, another parameter, a capability, or what its summary says it
        // reads, writes or stores there. One it does not reaches nothing the caller sees.
        let beyond = |i: usize, r: &str| {
            let mut rs = Vec::new();
            f.ret.regions(&mut rs);
            for (j, q) in f.params.iter().enumerate() {
                if j != i {
                    q.ty.regions(&mut rs);
                }
            }
            for c in f.caps {
                rs.extend(c.region.iter().cloned());
                c.effect_args.iter().for_each(|(t, _)| t.regions(&mut rs));
            }
            rs.iter().any(|x| x == r)
                || summary.gets.contains(r)
                || summary.puts.iter().any(|s| s.region() == Some(r))
                || summary.stores.values().any(|rs| rs.contains(r))
        };
        // Each parameter that is or borrows an owner binds the region its argument's type is
        // branded with (R-Owner). An unbranded argument (a new owner moved in, a `Buf` slot's
        // owner lent) opens a fresh region, which nothing outside the call may name: lent for a
        // region the callee names beyond the parameter, it is W-Name. The callee names that
        // region by the parameter, or by the brand its type writes where that is a region
        // parameter or `_`, as its body and summary do (R-Home clause 6).
        let mut owner_regions = vec![None; f.params.len()];
        for (i, p) in f.params.iter().enumerate() {
            if !binds_region(&p.ty) {
                continue;
            }
            let brand = (p.ty.owner_brand())
                .map(|b| if b == CALLER { AMBIENT } else { b })
                .filter(|b| *b == AMBIENT || rparams.iter().any(|r| r == b));
            let named = (args.get(i).zip(tys.get(i))).and_then(|(a, t)| {
                if matches!(p.ty, Ty::Borrow(..))
                    && (beyond(i, &p.name) || brand.is_some_and(|b| beyond(i, b)))
                {
                    self.owner_operand_region(a, t, a.span)
                } else {
                    t.owner_brand().map(str::to_string)
                }
            });
            let r = named.unwrap_or_else(|| self.fresh_region_id(&p.name).name().to_string());
            if !RESERVED_REGIONS.contains(&p.name.as_str()) {
                inst.fix(&p.name, &r, &|| format!("argument {}", i + 1), true);
            }
            owner_regions[i] = Some(r);
        }
        let amb = self.ambient_reg();
        let inst_region = |inst: &RegionInst, r: &str| {
            let slot = if r == CALLER { AMBIENT } else { r };
            let unfixed = if slot == AMBIENT { amb } else { r };
            inst.get(slot).unwrap_or(unfixed).to_string()
        };
        if !ok {
            let ret = if checked_targs.is_none() {
                Ty::Error
            } else {
                ret_sub.map_regions(&|r| inst_region(&inst, r))
            };
            self.init_by_call(ctx, flow, &outs, span);
            return (ExprInfo::new(ret, eff).with_origins(origins)).with_lent(lent_loan);
        }
        let ambient = |a: &str| format!("the ambient region of this call to `{a}`");
        let words = (callee, &ambient as &dyn Fn(&str) -> String);
        // `heap` and `home` are the same everywhere; the type check compares them.
        let admits = |slot: &str| {
            slot == AMBIENT
                || (f.tparams.iter())
                    .any(|tp| tp.bound.sort == ParamSort::Region && tp.name == slot)
        };
        // The `_` of a root's signature is the heap, to its callers as to its body (R-Home clause 2).
        let (mut caps_of, mut params_of) = (Cow::Borrowed(f.caps), Vec::new());
        if f.root {
            inst.fix(AMBIENT, prelude::HEAP, &|| ambient(callee), true);
            for p in caps_of.to_mut() {
                let home = p.region.take().filter(|r| r != AMBIENT);
                p.region = Some(home.unwrap_or_else(|| prelude::HEAP.into()));
                for (t, _) in &mut p.effect_args {
                    *t = t.subst_region(AMBIENT, prelude::HEAP);
                }
            }
            params_of = (f.params.iter())
                .map(|p| p.ty.subst_region(AMBIENT, prelude::HEAP))
                .collect();
        }
        let params = (f.params.iter().map(|p| &p.ty).enumerate())
            .map(|(i, t)| params_of.get(i).unwrap_or(t));
        let at = (&mut inst, CallSlots::Signature);
        // An owner argument is in the region it brings (above), a new owner's fresh one too, so
        // the brand its parameter writes is paired with that region (R-Home clause 6).
        let at_regions: Cow<[Ty]> = if owner_regions.iter().any(Option::is_some) {
            let brand =
                |(t, r): (&Ty, &Option<String>)| r.as_deref().map_or(t.clone(), |r| t.branded(r));
            Cow::Owned(tys.iter().zip(&owner_regions).map(brand).collect())
        } else {
            Cow::Borrowed(&tys[..])
        };
        self.fix_call_slots(
            at,
            (&caps_of, &got),
            (params, &at_regions),
            (&admits, words),
            span,
        );
        // A region parameter that nothing above fixed, which the result alone names, is the
        // region the expected type has there, else the caller's ambient region: the callee was
        // handed nothing in it, so its result holds nothing there (R-Home clause 6).
        for p in &rparams {
            if inst.get(p).is_none() {
                let r = (wanted.iter())
                    .find(|(s, _)| s == p)
                    .map_or(amb, |(_, r)| r);
                inst.fix(p, r, &|| "the expected type".to_string(), true);
            }
        }
        for (((p, t), a), r) in f.params.iter().zip(&tys).zip(args).zip(&owner_regions) {
            if inst.unfailed(&p.ty) {
                let mut inst_pt =
                    p.ty.map_regions(&|r| inst_region(&inst, r))
                        .subst_indexed(&subx);
                let mut t = Cow::Borrowed(t);
                if let Some(r) = r {
                    inst_pt = inst_pt.branded(r);
                    t = Cow::Owned(t.branded(r));
                }
                self.expect_ty(&inst_pt, &t, a.span);
            }
        }
        let at = (&inst, |r: &str| inst_region(&inst, r));
        self.cap_instance_check((f.caps, &got), &sub, at, span, &what);
        // What the callee writes into raw storage in a region is that storage's to reclaim.
        if let Some(ts) = &checked_targs {
            for (tp, t) in TypeParam::types(f.tparams).zip(ts) {
                for r in summary.stores.get(&tp.name).into_iter().flatten() {
                    let r = inst_region(&inst, r);
                    self.check_raw_store(ctx, &what, (tp, t), &r, span);
                }
            }
        }
        let bounded =
            (f.bound).and_then(|b| Some((b.to_string(), self.idx.fn_bound(f.name)?.clone())));
        let cbs = f.params.iter().zip(&closures).zip(args).zip(&per_arg);
        for (((p, c), arg), o) in cbs {
            let Ty::Fn(_) = &p.ty else { continue };
            // The closure supplied is an extent bounded by each bound it runs under, entered
            // here: a bounded callee's (R-Residual clause 2) and the names and ground atoms of
            // the callback type's envelope (R-Envelope clause 12; its edges are checked below,
            // with R-Edge's).
            if let Some((a, allowed)) = &bounded {
                let what = format!(
                    "`{callee}` runs within `{a}`, so the callback passed for `{}` does too",
                    p.name
                );
                let call = (what.as_str(), a.as_str(), allowed, Rule::Residual);
                self.closure_extent((ctx, flow), call, (c.as_deref(), o), arg);
                let mut calls = ctx.callback_args(std::slice::from_ref(arg));
                calls.extend(c.iter().flat_map(|c| c.eff.calls.iter().cloned()));
                self.callback_edges_within(ctx, &calls, allowed);
            }
            let who = format!("the callback passed for `{}`", p.name);
            self.envelope_extent((ctx, flow), (&who, &p.ty), (c.as_deref(), o), arg);
        }
        let reach = self.unit_reach(f.unit).join(instances);
        let mut here = call_eff(&got, Some(&summary), reach, ctx.shield);
        // A suspending call on a call-graph cycle nests the callee's frame in its caller's
        // without bound: it is a chunk of the `Alloc` capability the call supplies for the
        // callee's first, taken here (R-FrameAlloc clause 5).
        let mut frame = None;
        if !here.susp.is_empty()
            && f.foreign.is_none()
            && let Some(me) = self.checking
            && self.same_cycle(me, f.unit)
        {
            match self.idx.frame_cap(f.caps) {
                Some(j) => {
                    frame = Some(j);
                    if let Some(id) = site {
                        self.literals.frames.insert(id, j);
                    }
                    self.frame_alloc_tail(&got[j], caps[j].span, &format!("`{callee}`'s frame"));
                }
                None => {
                    let msg = format!(
                        "this call may suspend, and `{callee}` is on a call-graph cycle with its caller: its frame is allocated per call, so `{callee}` takes an `Alloc` capability parameter for it"
                    );
                    self.err_blamed(
                        Rule::FrameAlloc,
                        span,
                        msg,
                        Vec::new(),
                        vec![here.susp_why(|_| true)],
                    );
                }
            }
        }
        self.bound_check(
            Some((ctx, flow)),
            (f, &what),
            (caps, &per_arg),
            &got,
            &summary,
            span,
        );
        let lent = ((f.params, &per_arg[..]), &tys[..]);
        let bounds = (f.caps, &got[..], &summary.bounds[..]);
        let enters = &summary.enters_backings;
        self.hold_inside_args((ctx, flow), bounds, lent, (enters, false), span);
        // The callee's facts, with the capabilities supplied here (R-Migrate, R-Loan).
        let moves = supplied(&summary.migrates, &got);
        if !moves.is_empty() {
            here.migrate(moves);
        }
        // That chunk goes back where the callee returns, after any move of the task it makes
        // (R-FrameAlloc clause 5, R-Migrate clause 2).
        if let Some(j) = frame.filter(|_| here.migrates()) {
            let doing = format!(
                "`{callee}` may move the task to another thread while its frame is a chunk of the capability supplied for `{}`, which takes it back where `{callee}` returns",
                f.caps[j].name
            );
            self.frame_hold_check(ctx, flow, &got[j], &here.strict_why(), (span, &doing));
        }
        // The callee reads through `Ref`s in the regions this call instantiates (R-DropRow:
        // ghost `get⟨r⟩` atoms through callees, as a perform's, decision 85).
        here.gets
            .extend(summary.gets.iter().map(|g| inst_region(&inst, g)));
        // The callee writes the storage of each region in `puts`. The storage behind a type
        // parameter is what the handles its type argument holds reach (`param_storage`).
        let mut puts: Vec<(Storage, BTreeSet<Storage>)> = (summary.puts.iter())
            .map(|g| {
                let here = match g {
                    Storage::Param(t) => self.param_storage(&sub, t),
                    Storage::Region(_) | Storage::Allocator(_) => {
                        BTreeSet::from([g.map_region(|r| inst_region(&inst, r))])
                    }
                };
                (g.clone(), here)
            })
            .collect();
        // The glue of the values it destroys at a type parameter behind an `&mut` argument
        // runs in the callee, which sees none of the region storage it writes (R-Spawn clause
        // 13); a value handed by value was written where it was handed (`handed`).
        let lent: Vec<&Ty> = (f.params.iter().zip(&tys))
            .filter(|(_, t)| matches!(t, Ty::Borrow(Mutability::Mut, ..)))
            .filter(|(p, _)| names_destroyed(&p.ty, &summary.destroys))
            .map(|(p, _)| &p.ty)
            .collect();
        puts.extend(self.lent_glue_puts((ctx, flow), &lent, (&summary.destroys, &sub)));
        let ran = Ran {
            who: callee,
            got: &got,
            tys: &tys,
            origins: &per_arg,
            code: CodeArgs {
                params: f.params,
                closures: &closures,
                args,
            },
        };
        if !summary.beside_tasks.is_empty() {
            let beside = beside_at(&summary.beside_tasks, |s| match s {
                Storage::Param(t) => self.param_storage(&sub, t),
                Storage::Region(_) | Storage::Allocator(_) => {
                    BTreeSet::from([s.map_region(|r| inst_region(&inst, r))])
                }
            });
            self.entered_beside((ctx, flow), ran, beside, span);
        }
        // A closure handed on enters its own capability parameters beside a task as those the
        // callee gives it, beside what the callee writes too.
        for (c, sum) in closures.iter().zip(&summary.callbacks) {
            let (Some(c), Some(sum)) = (c, sum) else {
                continue;
            };
            for (j, i) in sum.given.iter().filter_map(|&(j, i)| Some((j, i?))) {
                let its = (c.cap_param_uids.get(j))
                    .and_then(|u| self.beside_tasks.get(&Entered::Cap(*u)));
                let (Some(by), Some(g)) = (its.cloned(), got.get(i)) else {
                    continue;
                };
                let mut written = Written {
                    puts: puts.iter().flat_map(|(_, at)| at).cloned().collect(),
                    ..Written::default()
                };
                for d in got.iter().filter(|d| d.uid != g.uid) {
                    self.clauses_write(ctx, d, &mut written);
                }
                for w in by {
                    match w {
                        PutBy::Own(s) => _ = written.puts.insert(s),
                        w => _ = written.unseen.insert(w),
                    }
                }
                self.enters_beside((ctx, flow), ran, g, written, span);
            }
        }
        if !puts.is_empty() {
            // A position's storage as the arguments hand it here: a type parameter's is what
            // its type argument reaches.
            let tps = self.scope.tparams.tps();
            let here_of = |s: &Storage| match s {
                Storage::Param(t) => {
                    (sub.iter().find(|(n, _)| n == t)).map_or_else(BTreeSet::new, |(_, a)| {
                        let mut out = BTreeSet::new();
                        self.idx.storage_regions(a, tps, &mut out);
                        out
                    })
                }
                Storage::Region(_) | Storage::Allocator(_) => {
                    BTreeSet::from([s.map_region(|r| inst_region(&inst, r))])
                }
            };
            // What an instance the callee makes writes inside a callback it gives it meets
            // what the closure's captures reach (clause 26).
            let gives = |i: usize, g: &Storage| {
                (summary.callbacks.get(i).and_then(Option::as_ref))
                    .is_some_and(|c| c.given_puts.contains(g))
            };
            let hides = |g: &Storage, i: usize, p: &Ty| match f.params.get(i) {
                Some(q) if quiet_callback(&q.ty, false) && !gives(i, g) => Hides::Nothing,
                _ => self.position_hides(&sub, p),
            };
            // An unbranded owner parameter's region is its own binder, as the callee's body
            // and summary name it (R-Home clause 6).
            let branded: Vec<Cow<'_, Ty>> = (f.params.iter())
                .map(
                    |p| match binds_region(&p.ty) && p.ty.owner_brand().is_none() {
                        true => Cow::Owned(p.ty.branded(&p.name)),
                        false => Cow::Borrowed(&p.ty),
                    },
                )
                .collect();
            let pts: Vec<&Ty> = (branded.iter().map(|t| t.as_ref()))
                .chain(&cap_pts)
                .collect();
            let declared = (&pts[..], f.tparams.into(), false);
            let puts: Vec<_> = (puts.iter())
                .map(|(g, here)| {
                    let hides = |i: usize, p: &Ty| hides(g, i, p);
                    let unnamed = self.unnamed_reach(g, declared, (&here_of, &hides), &handed);
                    (g, here, unnamed)
                })
                .collect();
            self.write_puts(ctx, flow, puts, callee, span);
        }
        let held = (summary.holds_params.iter())
            .map(|(i, why)| (*i, supplied(why, &got)))
            .filter(|(_, why)| !why.is_empty());
        self.held_args_check(ctx, flow, held, |_| false, &per_arg, span, &what);
        // The callee holds a supplied capability's own token across that capability's
        // migration (`holds_tokens`): where the one supplied migrates so, the token moves.
        for (j, why) in &summary.holds_tokens {
            let moves = supplied(why, &got);
            let (Some(g), Some(p)) = (got.get(*j), f.caps.get(*j)) else {
                continue;
            };
            if !moves.is_empty() {
                let doing = format!(
                    "`{callee}` may move the task to another thread through the capability supplied for `{}` while it holds that capability",
                    p.name
                );
                self.token_hold_check(ctx, flow, g, &moves, (span, &doing));
            }
        }
        // The callee holds the `Free` of a frame chunk taken from a supplied capability across a
        // move of that frame (`holds_frames`): where the supply moves it, that `Free` moves.
        if !summary.holds_frames.is_empty() {
            let refs: Vec<&CapInfo> = got.iter().collect();
            let doing = format!("`{callee}`");
            let at = |_: &Self, why: &Fact| supplied(why, &got);
            let holds = &summary.holds_frames;
            self.holds_frames_at(ctx, flow, holds, &refs, &at, (span, &doing));
        }
        // Code on the path of an abort through a supplied capability may move the task while
        // that abort carries its value (`holds_aborts`): where the supply moves it, that value
        // moves (R-Migrate clause 3).
        for (j, why) in &summary.holds_aborts {
            let moves = supplied(why, &got);
            let (Some(g), Some(p)) = (got.get(*j), f.caps.get(*j)) else {
                continue;
            };
            if !moves.is_empty() {
                let doing = format!(
                    "`{callee}` may move the task to another thread on the path of an abort through the capability supplied for `{}`",
                    p.name
                );
                self.abort_hold_check(ctx, flow, g, &moves, (span, &doing));
            }
        }
        if let Some((a, allowed)) = &bounded {
            let parts = (&closures[..], &tys[..], &per_arg[..]);
            let charged: Vec<(usize, ChargedBy)> = (entered.iter())
                .map(|&i| (i, self.charged_by(&f.params[i].ty)))
                .collect();
            let args = (&charged[..], parts, (f.caps, &got[..], &summary.bounds[..]));
            self.bound_supply(ctx, flow, (callee, a, allowed), args, span);
            if let Some(ts) = &checked_targs {
                let targs = (f.tparams, &ts[..]);
                self.bound_destroyed_args((callee, a, allowed), targs, &summary.destroys, span);
            }
        }
        let at = (self.at.map(Point::At), span, what.as_str());
        let parts = (&closures[..], &tys[..], &per_arg[..]);
        here.join(self.enter_arg_backings(ctx, flow, entered, parts, at));
        let sched = supplied(&summary.sched, &got);
        if !sched.is_empty() {
            here.schedule(sched);
        }
        // A closure the callee hands to an op of an exclusive capability runs under its
        // receiver loan: one that reaches a scheduling point leaves the loan held there, whether
        // the callee made it (`holds_loans`) or the caller supplied it as a callback (R-Loan).
        // A callback parameter of this code handed there, as it is or called by the closure,
        // is a scheduling point whose code is unknown (R-Loan clause 7), whose loan only this
        // code sees (its caller meets its own where it supplies the closure), so only this
        // call's entry holds the loan for it.
        summary.hold_loans_at(&got, &mut here);
        let mut runs_callback = Vec::new();
        for (((c, x), sum), p) in closures
            .iter()
            .zip(args)
            .zip(&summary.callbacks)
            .zip(f.params)
        {
            let Some(sum) = sum else {
                continue;
            };
            let sched = c.as_ref().is_some_and(|c| c.eff.sched);
            let runs = c.as_ref().is_some_and(|c| !c.eff.calls.is_empty())
                || !ctx.callback_args(std::slice::from_ref(x)).is_empty();
            // One the callee calls the closure with counts too: the closure may hand it code
            // that does.
            let under = (summary.loans.calls.iter())
                .filter(|(_, at, h)| {
                    h.of == LoanOf::Receiver && matches!(at, LoanSite::Callback(n) if *n == p.name)
                })
                .map(|(j, ..)| *j);
            let given = sum.given.iter().filter_map(|&(_, j)| j);
            for g in under.chain(given).filter_map(|j| got.get(j)) {
                let why = g.cause(Narrowing::Attr(BoundAttr::Shared));
                if g.sig.attrs.recv != Recv::Excl {
                    continue;
                } else if sched {
                    here.hold(g.uid, why);
                } else if runs {
                    runs_callback.push((g.uid, why));
                }
            }
        }
        // What the call may enter: the capabilities given, through Δ_inst, and the closures
        // passed, at the callee's scheduling points too. A borrow of their state may be neither
        // live across the call nor an argument (R-Loan).
        let mut entry = here.clone();
        for (u, why) in runs_callback {
            entry.hold(u, why);
        }
        for c in closures.iter().flatten() {
            entry.join_here(c.eff.clone());
        }
        entry.calls.extend(ctx.callback_args(args));
        let loans = self.entry_check(ctx, flow, &entry, &per_arg, false, (span, &what));
        here.loans.join(loans);
        // What the callee itself did beside those tasks its summary says (`beside_tasks`).
        let lent = ((f.params, &per_arg[..]), &tys[..]);
        self.hold_inside_args((ctx, flow), bounds, lent, (enters, true), span);
        // What only the supplied capabilities and closures tell: loans the callee holds on its
        // capability parameters (R-Loan, R-NoReentry), a receiver loan at a scheduling point as
        // far as this call holds it (`entry`).
        let given = (
            &got[..],
            f.params,
            &closures[..],
            args,
            (&pts[..], &per_arg[..]),
        );
        let loans = self.summary_loans(ctx, flow, &summary.loans, given, (callee, &[]), span);
        here.loans.join(loans);
        // And the glue of the type arguments the callee destroys with the capabilities it gives
        // them, as a destruction meets its glue's (R-Loan, R-NoReentry).
        self.pool_glue_met(ctx, flow, pool_glue, &mut here);
        // An op result of a capability argument may leave through the result or an `&mut`
        // argument: it depends on that capability's state, or on the state of one in its Δ_inst
        // (R-Escape, R-Loan); a region owner built over it holds its instance.
        let node_of = |j: &usize| got.get(*j).and_then(|c| c.node);
        let borrowed: BTreeSet<usize> = (summary.borrows_caps.iter())
            .filter_map(|j| got.get(*j))
            .flat_map(|c| self.instance_lends(ctx, flow, c))
            .chain(summary.holds_caps.iter().filter_map(node_of))
            .collect();
        let parts = (&tys[..], &holders[..], &per_arg[..], &arg_lent[..]);
        self.clauses_store(ctx, flow, (&tys, &per_arg), &got, span);
        self.write_back(ctx, flow, parts, (&[], &borrowed), span);
        // What the arguments hand besides their origins (`cross_args`): the owners of the
        // regions they live in. The result gains them wherever it may hold what the callee was
        // handed: declaring no origins, anywhere it can hold a borrow; declaring them, in an
        // abstract value it holds by value, whose type names no region a declared origin could.
        let owners: BTreeSet<usize> = (tys.iter())
            .flat_map(|t| self.region_owners(ctx, flow, t))
            .collect();
        let hides = if f.ret.declared_origins().is_none() {
            origins.extend(borrowed);
            self.carries_borrow(&ret_sub)
        } else {
            use super::index::Owns;
            (self.idx.owns(&ret_sub, self.scope.tparams.tps())).any(Owns::MAY_DROP)
        };
        if hides {
            origins.extend(owners);
        }
        // The callee hands code taking edges to a suspending op, whose `with` the handlers it
        // takes them to must enclose (R-Envelope clause 13).
        if !summary.kept.is_empty() {
            let handed = |g: &str| {
                let i = f.params.iter().position(|p| p.name == g);
                let c = i.and_then(|i| closures.get(i)?.as_deref());
                let mut calls = c.map_or_else(Vec::new, |c| c.opaque.clone());
                let passed = i.and_then(|i| args.get(i));
                calls.extend(
                    passed
                        .into_iter()
                        .flat_map(|a| ctx.callback_args(std::slice::from_ref(a))),
                );
                (c.map(|c| c.eff.clone()), calls)
            };
            let who = format!("`{callee}`");
            let supplied = |i: usize| got.get(i).cloned();
            let at = (who.as_str(), span);
            self.meet_kept(ctx, &summary.kept, supplied, handed, at, &mut here);
        }
        let cbs = (f.params.iter().zip(&closures)).zip(&summary.callbacks);
        for (((p, c), sum), (a, o)) in cbs.zip(args.iter().zip(&per_arg)) {
            let Some(sum) = sum else { continue };
            let mut env = sum.env;
            if let Some(x) = f.foreign {
                let Some(c) = c else {
                    self.err(Rule::Type, span, format!("`{}` expects a closure", p.name));
                    continue;
                };
                if x.abi == Abi::C && !c.eff.aborts.is_empty() {
                    self.err_blamed(
                        Rule::FfiUnwind,
                        span,
                        format!("callback `{}` passed to extern \"C\" `{callee}` may abort; an A edge cannot cross a plain \"C\" frame (declare \"C-unwind\")", p.name),
                        Vec::new(),
                        vec![c.eff.aborts_why(|_| true)],
                    );
                }
                if !c.eff.susp.is_empty() {
                    self.err_blamed(
                        Rule::FfiUnwind,
                        span,
                        format!("callback `{}` passed to extern `{callee}` may suspend; an S edge cannot cross a foreign frame", p.name),
                        Vec::new(),
                        vec![c.eff.susp_why(|_| true)],
                    );
                }
                // A callback the closure calls crosses the foreign frame too.
                env = env.intersect(Edges {
                    a: x.abi != Abi::C,
                    s: false,
                });
            }
            // One it is given may do all that the capability can, seen here or not.
            for c in (sum.given.iter()).filter_map(|&(_, j)| got.get(j?)) {
                let takes = here.takes.iter().filter(|t| t.cap == c.uid);
                self.record_way(takes, span, &eff::Taking::Hands(callee, c.sig.key()));
            }
            // A callback passed on, or one the passed closure calls, takes the callee's envelope.
            let mut calls = ctx.callback_args(std::slice::from_ref(a));
            // What it does with the capabilities the callee calls it with, a callback of this
            // code passed on does with this code's.
            for g in &calls {
                let given = (sum.given.iter()).filter_map(|&(i, j)| match j {
                    Some(j) => Some((g.clone(), i, Some(got.get(j)?.uid))),
                    None => Some((g.clone(), i, None)),
                });
                here.given.extend(given);
            }
            if let Some(c) = c.as_deref().filter(|c| c.reads_holder()) {
                let own = sum
                    .given
                    .iter()
                    .filter_map(|&(i, j)| Some((i, got.get(j?)?)));
                let made = sum.given.iter().filter(|(_, j)| j.is_none());
                let to = Holder {
                    who: &format!("`{callee}`"),
                    given: got.iter().collect(),
                    own: own.collect(),
                    own_made: made.map(|&(i, _)| i).collect(),
                    values: beside_closures(&closures, &per_arg),
                    makes: self.makes_owner(&p.ty, f.tparams.into()),
                };
                self.handed_on(ctx, flow, c, to, a.span, &mut here);
            }
            // What the callee holds across its calls of this callback, or hands it there: its
            // own state that may not move, and the arguments `holds` names. Callbacks the
            // argument passes on, or that the passed closure calls, run there too and carry it
            // to this code's caller.
            let mut pin = Pin {
                why: (sum.pinned.iter())
                    .map(|(at, m, why)| (*at, m.clone(), supplied(why, &got)))
                    .filter(|(_, _, why)| !why.is_empty())
                    .collect(),
                locked: sum.locked,
                ..Pin::giving((sum.given.iter()).filter_map(|&(_, j)| got.get(j?)))
            };
            // One the callee does not name, a clause of a capability it was supplied may have
            // made, or one it made may run: what those write is in view here.
            if sum.given.iter().any(|(_, j)| j.is_none()) {
                pin.join(&Pin::giving(&got));
            }
            for g in &sum.given_puts {
                match g {
                    Storage::Param(t) => pin.puts.extend(self.param_storage(&sub, t)),
                    Storage::Region(_) | Storage::Allocator(_) => {
                        pin.puts.insert(g.map_region(|r| inst_region(&inst, r)));
                    }
                }
            }
            // The callee calls it in tasks of the executors supplied for `tasks`, or of one it
            // installs itself (R-Held clause 8): the closure takes edges only to that executor
            // (of a forwarding instance, its executors), checked here as the task's own literal
            // is where it is handed over, and none to one it cannot name. A callback of this
            // code it passes on, or calls, carries the requirement to this code's caller.
            let who = c.is_some().then(|| {
                format!(
                    "the callback passed for `{}`, which `{callee}` calls in a task,",
                    p.name
                )
            });
            pin.task_local = sum.task_local;
            for g in sum.tasks.iter().filter_map(|&j| got.get(j)) {
                // One parameter's tasks run under the instance supplied for it, or one of its
                // executors if it forwards: only those stand for one another, as for a task's
                // own literal; another parameter's tasks are other tasks.
                let execs: Vec<&CapInfo> = match g.forwards.is_empty() {
                    true => vec![g],
                    false => (ctx.scope_caps().map(|(_, k)| k))
                        .filter(|k| g.forwards.contains(&k.uid))
                        .collect(),
                };
                for k in &execs {
                    if ctx.unit_caps.contains(&k.uid) {
                        pin.tasks.insert(k.uid);
                    } else {
                        pin.task_local = true;
                    }
                    if let Some(c) = c.as_deref() {
                        let others = (execs.iter()).filter(|o| o.uid != k.uid);
                        let eff = others.fold(c.eff.clone(), |e, o| e.without_level(o.level));
                        self.task_edges(ctx, k, &eff, span, who.as_deref());
                    }
                }
            }
            if let Some(c) = c.as_deref() {
                let edges = c.eff.edges();
                if sum.task_local && edges != Edges::default() {
                    self.err_blamed(
                        Rule::Held,
                        span,
                        format!("`{callee}` calls the callback passed for `{}` in a task of an executor it installs itself, which the callback cannot perform on, and the callback takes edges {edges}: a task takes edges only to its executor (R-Held clause 8); handle the op inside the callback", p.name),
                        Vec::new(),
                        vec![c.eff.edges_why(edges)],
                    );
                }
            }
            let mut opaque = None;
            // Of what it pinned, that which it may hand the closure, whose own frames alone move
            // by a handler it installs: its own where it says so, an argument but for a `fn`.
            let (mut handed, mut reached) = (Vec::new(), BTreeSet::new());
            let mut given = Pin {
                handed: sum.handed,
                ..Pin::default()
            };
            if sum.handed {
                handed.clone_from(&pin.why);
            }
            for t in &sum.handed_of {
                let Some((_, ty)) = sub.iter().find(|(n, _)| n == t) else {
                    continue;
                };
                let hands = |what: &str| {
                    let m = format!(
                        "`{callee}` hands the callback passed for `{}` values of `{t}`, {what}",
                        p.name
                    );
                    (span, m, fixed())
                };
                if !self.portable(ty) {
                    handed.push(hands(&format!("here `{ty}`, which is not portable")));
                    match self.portable_but_for(ty) {
                        Some(of) => given.handed_of.extend(of),
                        None => given.handed = true,
                    }
                }
                if !self.carries_borrow(ty) {
                    continue;
                }
                // What such a value borrows it has from an argument, or from a capability whose
                // ops answer one; not from code, which answers no borrow of what it captured
                // (W-ClosureBorrow).
                for (i, o) in per_arg.iter().enumerate() {
                    let code = closures.get(i).is_some_and(Option::is_some)
                        || matches!(f.params.get(i).map(|p| &p.ty), Some(Ty::Fn(_)));
                    if code {
                        continue;
                    }
                    self.hand_over(ctx, flow, o, None, &mut given);
                    reached.extend(flow.reach(o).iter().copied());
                    if let Some(d) = self.non_portable_dep(ctx, flow, o) {
                        handed.push(hands(&format!(
                            "which may borrow what argument {} does, {}",
                            i + 1,
                            ctx.non_portable_storage(d)
                        )));
                    }
                }
                let asks = |c: &CapParam| c.effect_args.iter().any(|(a, _)| mentions(a, t));
                if f.caps.iter().any(asks) {
                    handed.push(hands("which may borrow what a capability supplied holds"));
                    given.handed = true;
                }
            }
            for &i in &sum.holds {
                let (Some(arg), Some(o)) = (args.get(i), per_arg.get(i)) else {
                    continue;
                };
                if let ExprKind::Var(x) = &arg.kind
                    && let Some(g) = ctx.callback_of(x)
                    && let Some(&Binding::Local(id)) = ctx.lookup(x)
                {
                    opaque.get_or_insert_with(|| g.to_string());
                    pin.nodes.insert(id);
                    continue;
                }
                let why = match closures.get(i).and_then(|h| h.as_deref()) {
                    Some(h) if !self.closure_portable(h) || !self.closure_tokens_portable(h) => {
                        Some((
                            format!("argument {}, a closure whose captures may not move", i + 1),
                            fixed(),
                        ))
                    }
                    _ => self.non_portable_dep(ctx, flow, o).map(|d| {
                        let w = format!(
                            "argument {}, which borrows {}",
                            i + 1,
                            ctx.non_portable_storage(d)
                        );
                        (w, self.portable_cause(ctx, d))
                    }),
                };
                let why = why.map(|(w, f)| {
                    (
                        span,
                        format!(
                            "`{callee}` holds {w} in its calls of the callback passed for `{}`",
                            p.name
                        ),
                        f,
                    )
                });
                let nodes = flow.reach(o);
                if !matches!(f.params.get(i).map(|p| &p.ty), Some(Ty::Fn(_))) {
                    handed.extend(why.clone());
                    self.hand_over(ctx, flow, o, None, &mut given);
                    reached.extend(nodes.iter().copied());
                }
                pin.why.extend(why);
                pin.nodes.extend(nodes);
            }
            if let Some(c) = c {
                let who = || format!("the callback passed for `{}` of `{callee}`", p.name);
                let within = self.supplied_within(c, (sum.env, Edges::ALL), who, span);
                if within && sum.locked && (c.eff.sched || c.eff.migrates()) {
                    // The callee runs it under a lock (R-Envelope clause 8).
                    let mut why = c.eff.sched_why();
                    why.extend(c.eff.strict_why());
                    self.err_blamed(
                        Rule::Envelope,
                        span,
                        format!("`{callee}` runs the callback passed for `{}` under a lock, and it may reach a scheduling point or migrate the task, even through a handler it installs (R-LockEnvelope)", p.name),
                        Vec::new(),
                        vec![why],
                    );
                }
                // The closure may move the task while the callee holds what it pinned, or while
                // its own frames hold what the callee hands it, which is among that.
                if c.moves_handed() {
                    let moves = c.moves_handed_why();
                    let whole = c.eff.migrates();
                    let (held, nodes) = match whole {
                        true => (&pin.why, &pin.nodes),
                        false => (&handed, &reached),
                    };
                    let opaque = opaque.as_ref().filter(|_| whole);
                    ctx.mark_migrated(nodes.iter().copied(), &moves);
                    let why = (held.first().map(|(s, m, _)| (*s, m.clone()))).or_else(|| {
                        opaque.map(|x| {
                            (span, format!("`{callee}` holds callback `{x}`, whose captures are unknown here, across its calls of the callback passed for `{}`", p.name))
                        })
                    });
                    // Blame (clause 10): the closure's migration, and the state pinned there.
                    let mut state: Fact =
                        (held.iter()).flat_map(|(_, _, f)| cause::held(f)).collect();
                    if opaque.is_some() {
                        state.insert(Cause::Fixed);
                    }
                    if let Some((at, m)) = why {
                        self.err_blamed(
                            Rule::Migrate,
                            span,
                            format!("the callback passed for `{}` may move the task to another thread, and `{callee}` holds state there that may not move", p.name),
                            vec![Note { span: at, msg: m, surface: None }],
                            vec![moves, state],
                        );
                    }
                }
                self.record_inside(&c.eff, span);
                here.join_here(c.eff.clone());
                calls.extend(c.eff.calls.iter().cloned());
            }
            pin.handed = given.handed;
            pin.handed_of = given.handed_of;
            self.callback_cleanup(ctx, (&what, p, sum), (c.as_deref(), a), &got, &mut here);
            // Code on the path of an abort out of the closure may move the task: what each of
            // its aborts carries must move with it, and a callback of this code it passes on or
            // calls carries the hold to this code's caller (R-Migrate clause 10).
            let held = supplied(&sum.aborts_held, &got);
            if !held.is_empty() {
                let doing = format!(
                    "`{callee}` may move the task to another thread on the path of an abort out of the closure passed for `{}`",
                    p.name
                );
                let eff = c.as_deref().map(|c| &c.eff);
                self.closure_abort_check(ctx, flow, (eff, &calls), &held, (span, &doing));
            }
            if matches!(&p.ty, Ty::Fn(f) if f.portable) {
                let arg = (c.as_deref(), a, o);
                self.spawn_check_arg(ctx, flow, arg, a.span, (&fixed(), Runs::Shared));
                // R-Migrate clause 12 (decisions 13690, 13691): the callee may run it on a
                // moved strand.
                if let Some(c) = c.as_deref()
                    && !self.closure_tokens_portable(c)
                {
                    let msg = format!(
                        "the closure passed for `{}`, a `portable` callback, captures a token whose capturing ops, or those of a token its handler is given, have parameter or result types that are not portable: performed from a strand the callee moved, they cross between threads",
                        p.name
                    );
                    self.err(Rule::Migrate, a.span, msg);
                }
            }
            ctx.restrict_callbacks(&calls, env);
            // A clause's callback has no caller to check the requirement: it takes no edge.
            if ctx.clause.is_some() && (pin.task_local || !pin.tasks.is_empty()) {
                ctx.restrict_callbacks(&calls, Edges::default());
            }
            ctx.pin_callbacks(&calls, &pin);
            here.calls.extend(calls);
        }
        let met = self.typed(ctx, flow, &closures, &tys, &per_arg);
        self.point_check(ctx, flow, (&here, &met), span, &what);
        // The callee initialised `x`, and holds what it ensures, only if it returned: its abort
        // edges leave `x` unset and learn nothing (R-EnsureFact clause 3).
        self.init_by_call(ctx, flow, &outs, span);
        if let Some(site) = site
            && promises
        {
            self.assume_ensured(ctx, flow, (site, &ret_sub), ensured);
        }
        self.bound_calls(ctx, flow, &here.calls, span);
        eff.join(here);
        let mut ret = f
            .ret
            .map_regions(&|r| inst_region(&inst, r))
            .subst_indexed(&subx);
        // A result lending a parameter's owner names the region that parameter bound here.
        if let Some(r) = lent_owner(f.params, f.ret).and_then(|i| owner_regions[i].as_ref()) {
            ret = ret.branded(r);
        }
        (ExprInfo::new(ret, eff).with_origins(origins)).with_lent(lent_loan)
    }

    /// What the callback `a` supplies for parameter `p` of `callee` does as cleanup, which only
    /// its code says (R-Envelope clause 5; `c`, its literal): what it suspends on as cleanup of
    /// its own capability parameters it does on the instances of `got` the callee hands it
    /// there, what it suspends on at all where the callee calls it as cleanup, and none of its
    /// own the callee keeps quiet (`CallbackSummary::quiet`). A callback of this code passed on,
    /// or that the literal calls, is this code's caller's to answer for in turn.
    fn callback_cleanup(
        &mut self,
        ctx: &mut Ctx,
        (callee, p, sum): (&str, &Param, &CallbackSummary),
        (c, a): (Option<&ClosureSig>, &Expr),
        got: &[CapInfo],
        here: &mut Eff,
    ) {
        // Each of the callee's callback's capability parameters the code answers for: itself,
        // or through a callback of this code handed it as its own `i`th.
        let mut handed: Vec<(usize, Option<(String, usize)>)> = Vec::new();
        for g in ctx.callback_args(std::slice::from_ref(a)) {
            let n = declared::fn_caps(Some(p)).len();
            handed.extend((0..n).map(|j| (j, Some((g.clone(), j)))));
            if sum.in_cleanup {
                here.cleanup_calls.insert(g);
            }
        }
        if let Some(c) = c {
            for (j, u) in c.cap_param_uids.iter().enumerate() {
                if c.eff.cleanup_on.contains(u) {
                    handed.push((j, None));
                }
                let on = c.eff.cleanup_handed.iter().filter(|(_, _, x)| x == u);
                handed.extend(on.map(|(g, i, _)| (j, Some((g.clone(), *i)))));
            }
            if sum.in_cleanup {
                here.cleanup_on.union(c.eff.susp_on.clone());
                here.cleanup_calls.union(c.eff.calls.clone());
            }
        }
        for (j, by) in handed {
            let on = (sum.cleanup_on.iter().filter(|(i, _)| *i == j))
                .filter_map(|(_, k)| got.get(*k))
                .flat_map(CapInfo::entered);
            match &by {
                Some((g, i)) if ctx.clause.is_none() => {
                    let on: Vec<_> = on.map(|u| (g.clone(), *i, u)).collect();
                    here.cleanup_handed.extend(on);
                }
                _ => here.cleanup_on.extend(on),
            }
            if !sum.quiet.contains(&j) {
                continue;
            }
            match by {
                Some((g, i)) if ctx.clause.is_none() => {
                    let quiet = BTreeSet::from([i]);
                    ctx.pin_callbacks(
                        [&g],
                        &Pin {
                            quiet,
                            ..Pin::default()
                        },
                    );
                }
                // A clause's callback has no caller to check it: it may.
                _ => {
                    let x = declared::fn_caps(Some(p)).get(j).map_or("", |c| &c.name);
                    self.err(
                        Rule::Envelope,
                        a.span,
                        format!("the callback passed for `{}` may suspend on its capability `{x}` as cleanup, and {callee} hands it one whose handler may cancel it there and takes no `Alloc` for a clause run its cleanup needs, or answers a type other than `()`", p.name),
                    );
                }
            }
        }
    }

    /// R-Bound: each capability `got` supplies for a capability parameter of `f`, which
    /// diagnostics call `what`, satisfies its bound, reported at the capability argument (`at`,
    /// else `span`) with the body lines that forced the bound. A bounded function's row bound,
    /// declared or inferred, is R-BoundSupply's, reported there (`bound_supply`).
    pub(super) fn bound_check(
        &mut self,
        scope: Option<(&Ctx, &Flow)>,
        (f, what): (Callee, &str),
        (at, args): (&[CapArg], &[BTreeSet<usize>]),
        got: &[CapInfo],
        summary: &InstSummary,
        span: Span,
    ) {
        let unit = (what, f.caps, f.bound.is_none(), f.public.then_some(f.name));
        let value_args = (at, (f.params, args), &BTreeSet::new());
        self.supply_check(scope, unit, value_args, got, summary, span);
    }

    /// `bound_check` for the capability parameters of any code unit: `(what, params, row,
    /// public)` names it, lists its parameters, says whether R-Bound checks rows and, for a
    /// `pub` function, its name: its undeclared components are `pub` defaults. A caller that
    /// misses one of an unpublished function (a package's `pub fn` with no committed entry, as
    /// one just made `pub`) is not blamed: the function is, with a fix writing the default out
    /// at its widest, which keeps what its callers relied on while it was private. With
    /// `scope`, the code supplying them, where the components that read it are compared
    /// (`Supplied`): `portable` of a token lent there, and `inside`, against the `with`s, the
    /// borrows the value arguments `args` (the unit's `vparams`, each with its origins) reach
    /// and, for a closure or callback local's call, what its literal captures (`captures`, the
    /// local's origins).
    pub(super) fn supply_check(
        &mut self,
        scope: Option<(&Ctx, &Flow)>,
        (callee, params, row, public): (&str, &[CapParam], bool, Option<&str>),
        (at, args, captures): (&[CapArg], ValueArgs, &BTreeSet<usize>),
        got: &[CapInfo],
        summary: &InstSummary,
        span: Span,
    ) {
        // The constraints on each capability parameter, in order, filed once (built at the
        // first unmet bound): a unit of many parameters keeps constraints on many.
        let mut by_cap: Option<Vec<Vec<&Constraint>>> = None;
        let caps = params.iter().zip(got).zip(&summary.bounds);
        for (i, ((p, c), b)) in caps.enumerate() {
            let token_moves =
                |ctx: &Ctx, flow: &Flow, c: &CapInfo| self.token_moves(ctx, flow, c, &fixed());
            let here = scope.map(|(ctx, flow)| Supplied {
                token_moves: &token_moves,
                ctx,
                flow,
                unit: (params, got, args),
                captures,
                i,
            });
            let needs = b.violations(&c.sig, row, here.as_ref().map(|h| h as &dyn Supply));
            // One diagnostic per unmet component, naming the constraint that requires it.
            for (need, placed) in needs {
                let requires = |n: &Narrowing| n.slot() == need.slot();
                let on_cap = by_cap.get_or_insert_with(|| {
                    let mut v = vec![Vec::new(); params.len()];
                    for k in &summary.why {
                        if let Need::Cap(j, _) = k.need
                            && let Some(l) = v.get_mut(j)
                        {
                            l.push(k);
                        }
                    }
                    v
                });
                let why: Vec<&Constraint> = (on_cap[i].iter().copied())
                    .filter(|k| matches!(&k.need, Need::Cap(_, n) if requires(n)))
                    .collect();
                let req = need.on(&p.name);
                // The failure the first constraint comes down to: itself, or, for an R-Bound at
                // a nested call, that call's own root; the message names only it, and each call
                // the chain passes through is a note.
                let root = why.first().map(|first| match &first.root {
                    Some(r) => (**r).clone(),
                    None => BoundRoot {
                        rule: first.rule,
                        span: first.span,
                        msg: first.msg.clone(),
                        req: req.clone(),
                        hops: Vec::new(),
                        admits: first.admits.clone(),
                    },
                });
                // A kind an inferred bound narrowed only for values the callee's body leaves
                // unguarded at an abort: the cause leads, and the guards are its fixes there.
                let held = match (&need, &placed) {
                    (Narrowing::Kind(op, _), None) => unguarded_across(&why).map(|vals| (op, vals)),
                    _ => None,
                };
                let (tail, notes) = match &root {
                    Some(_) if held.is_some() => (
                        String::new(),
                        (why.iter())
                            .map(|k| Note {
                                span: k.span,
                                msg: k.provenance(),
                                surface: None,
                            })
                            .collect(),
                    ),
                    Some(r) => (
                        format!("{req} required: {}: {}", r.rule, r.msg),
                        (r.hops.iter().cloned())
                            .chain([Note {
                                span: r.span,
                                msg: format!("{} required here", r.req),
                                surface: None,
                            }])
                            .chain(why[1..].iter().map(|k| Note {
                                span: k.span,
                                msg: format!("{req} also required: {}", k.innermost()),
                                surface: None,
                            }))
                            .collect(),
                    ),
                    None => match pub_default_hint(p, &need).filter(|_| public.is_some()) {
                        Some(h) => (format!("{req}, {h}"), Vec::new()),
                        None if public.is_some() && p.infers_halt() && need == halts() => {
                            let own = match public.is_some_and(|f| self.unsafe_halts(f)) {
                                true => {
                                    ", or, where the `unsafe` code it reaches stands a panic that unwinds, declare `{panic: raise}`"
                                }
                                false => "",
                            };
                            let msg = format!(
                                "{req}, as its interface says; install a `terminal` handler around the call (`PanicIsFatal`){own}"
                            );
                            (msg, Vec::new())
                        }
                        None => {
                            // Sharing is the supplier's to declare: the row of the parameter
                            // it was passed in, or its handler where `shared` would do;
                            // otherwise why its token may not move (R-ShareCap).
                            let fix = match &need {
                                Narrowing::Attr(a @ (BoundAttr::Shared | BoundAttr::Portable))
                                    if placed.is_none() =>
                                {
                                    (self.share_fix(scope.map(|(ctx, _)| ctx), c, *a))
                                        .map_or(String::new(), |f| format!(": {f}"))
                                }
                                Narrowing::Attr(BoundAttr::Any) if c.handler.is_none() => {
                                    format!(
                                        ": write `{} any` in the row that gives it",
                                        c.sig.effect
                                    )
                                }
                                _ => String::new(),
                            };
                            (format!("{req}, as declared{fix}"), Vec::new())
                        }
                    },
                };
                let default = pub_default_hint(p, &need).is_some();
                let relocate = match why.is_empty() && default {
                    true => self.unpublished_default(public, p, &need),
                    false => None,
                };
                // A kind it misses: name the one supplied beside the one admitted; a component
                // the place decides: say why it misses there.
                let has = match (&need, &placed) {
                    (_, Some((why, _))) => format!("{why}; "),
                    // A token held across a migration in the callee: why this one may not move.
                    (Narrowing::Attr(a @ (BoundAttr::Shared | BoundAttr::Portable)), None)
                        if root.is_some()
                            && !c.sig.portable_token()
                            && !self.shared_would_port(c) =>
                    {
                        (self.share_fix(scope.map(|(ctx, _)| ctx), c, *a))
                            .filter(|_| c.handler.is_some())
                            .map_or(String::new(), |f| format!("{f}; "))
                    }
                    (Narrowing::Kind(op, _), _) => (c.sig.kinds.get(op))
                        .map_or(String::new(), |k| format!("it supplies `{op}: {k}`; ")),
                    _ => String::new(),
                };
                // Narrowing the supplied capability's own bound, where it is one, meets it.
                let facts = vec![placed.map_or_else(|| c.cause(need.clone()), |(_, f)| f)];
                let at_span = at.get(i).map_or(span, |c| c.span);
                // A token the callee holds across a migration: a `catch` around the call, whose
                // `Throw` is portable, or the supplying handler declared `shared`, admits it.
                let migrated = matches!(
                    &need,
                    Narrowing::Attr(BoundAttr::Shared | BoundAttr::Portable)
                ) && root.as_ref().is_some_and(|r| r.rule == Rule::Migrate);
                let supply = Some(SupplyFix {
                    catch: (c.sig.effect == "Throw").then_some(span),
                    handler: (c.handler.as_deref())
                        .filter(|_| self.shared_would_port(c))
                        .map(|h| (h.to_string(), c.sig.key())),
                })
                .filter(|s| migrated && (s.catch.is_some() || s.handler.is_some()));
                let d = self.err_blamed(
                    Rule::Bound,
                    at_span,
                    match held {
                        Some((op, vals)) => {
                            let (aborts, each) = match vals.len() {
                                1 => ("an abort", "it"),
                                _ => ("aborts", "each"),
                            };
                            let supplies = (c.sig.kinds.get(op))
                                .map_or(String::new(), |k| format!(" (`{op}: {k}`)"));
                            let owed = vals[0].0;
                            let vals = match vals.iter().all(|(o, _)| *o == owed) {
                                true => {
                                    let vs: Vec<&str> = vals.iter().map(|(_, v)| &v[..]).collect();
                                    format!("{owed} {}", vs.join(" and "))
                                }
                                false => {
                                    let vs: Vec<String> =
                                        vals.iter().map(|(o, v)| format!("{o} {v}")).collect();
                                    vs.join(" and ")
                                }
                            };
                            format!(
                                "{callee} holds {vals} across {aborts} that the `{}` capability supplied for `{}` unwinds past{supplies}: guard {each} with `… on_abort {{ … }}` where it may abort, or consume it before; else {callee} requires {req}",
                                c.sig.key(), p.name,
                            )
                        }
                        None => format!(
                            "the `{}` capability supplied for `{}` does not satisfy {callee}'s bound: {has}{tail}{}",
                            c.sig.key(), p.name, halting_inside(&need, public, (params, got), c),
                        ),
                    },
                    notes,
                    facts,
                );
                if let Some(d) = d.and_then(|i| self.diags.get_mut(i)) {
                    if d.relocate.is_none() {
                        d.relocate = relocate;
                    }
                    if d.supply.is_none() {
                        d.supply = supply.map(Box::new);
                    }
                    if d.root.is_none() {
                        // This call is a hop of any chain that comes down through it.
                        d.root = root.map(|mut r| {
                            // A bound narrowed to exclude migrating handlers refuses this call
                            // too where it supplies one.
                            r.admits = r.admits.filter(|a| {
                                !got.iter().any(|c| {
                                    c.handler.is_some()
                                        && c.sig.migrates
                                        && c.sig.effect == a.param.effect
                                })
                            });
                            let hop = Note {
                                span: at_span,
                                msg: format!("{callee} needs {req} here"),
                                surface: None,
                            };
                            r.hops.insert(0, hop);
                            Box::new(r)
                        });
                    }
                }
                self.chain(d, why);
            }
        }
    }

    /// Where a caller's failure to supply `pub` default `need` of capability parameter `p` of
    /// `pub` function `public` is blamed when `public` is unpublished (a
    /// package's `pub fn` with no committed entry, as a helper just made `pub`): at `p`,
    /// declaring the default at its widest, which keeps every verdict its callers had while it
    /// was private (R-Interface, Modularity F5). `None` for a published function.
    fn unpublished_default(
        &self,
        public: Option<&str>,
        p: &CapParam,
        need: &Narrowing,
    ) -> Option<Box<Declare>> {
        let interfaces = &self.idx.program().interfaces;
        let (f, iface) = public.and_then(|f| Some((f, interfaces.unpublished.get(f)?)))?;
        let mut whole = p.clone();
        widen(&mut whole.bound, need);
        Some(Box::new(Declare {
            before: format!(
                "`{f}` is `pub` with no entry in `{iface}` yet, and its undeclared {} takes the `pub` default, which its callers did not need while it was private: declare `",
                need.on(&p.name)
            ),
            param: whole,
            after: "`".into(),
            applicable: true,
        }))
    }

    /// A perform on capability `info`, named `cap` here: its instance and what that depends on
    /// must still be owned (R-Escape), and on this thread (R-Migrate, `stale_use`).
    fn perform_use(&mut self, ctx: &mut Ctx, flow: &Flow, info: &CapInfo, cap: &str, span: Span) {
        self.cap_use(ctx, flow, info, cap, span);
        self.stale_use(ctx, flow, [info.uid], span, "this perform");
    }

    /// A built-in performing `op` on capability `info` (an allocation, `resize_raw`,
    /// `free_raw`): `op_eff`, and what its clause writes, written here as at a perform: a bound
    /// instance's through its node (`run_writes`, `held_puts`). An owner's capability, which no
    /// binding holds, wrote what entering it writes at its use (`recheck_caps`).
    pub(super) fn enter_op(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        info: &CapInfo,
        op: &str,
        span: Span,
    ) -> Eff {
        if info.level != OPAQUE
            && let Some(h) = info.node
        {
            self.run_writes(ctx, flow, h, Some((&[], None)), span);
        }
        self.op_eff(ctx, info, op)
    }

    /// What code whose body is unseen here writes, by its declared parameter types `pts` as
    /// instantiated here under `tps` (R-Spawn clause 22): the storage each names through `Ref`,
    /// `Rc` and `Gen` handles and behind non-`copy` type parameters.
    pub(super) fn declared_puts(&self, pts: &[Ty], tps: TParams<'_>) -> BTreeSet<Storage> {
        let mut out = BTreeSet::new();
        for t in pts {
            out.extend(self.declared_storage(t, tps));
        }
        out
    }

    /// The storage a parameter of type `t` names under `tps` through handles
    /// (`handle_storage`). A field binder's storage is its reflected type's.
    fn declared_storage(&self, t: &Ty, tps: TParams<'_>) -> BTreeSet<Storage> {
        let walk = |t: &Ty, out: &mut BTreeSet<Storage>| self.idx.handle_storage(t, tps, out);
        let mut named = BTreeSet::new();
        walk(t, &mut named);
        self.expand_binders(&mut named, &walk);
        named
    }

    /// `named` with each field binder's storage replaced by its reflected type's, as `walk`
    /// reads that type.
    fn expand_binders(
        &self,
        named: &mut BTreeSet<Storage>,
        walk: &dyn Fn(&Ty, &mut BTreeSet<Storage>),
    ) {
        let mut expanded = BTreeSet::new();
        // Each binder once: a reflected type may name its own binder again.
        while let Some((f, of)) = (named.iter()).find_map(|g| match g {
            Storage::Param(f) if !expanded.contains(f) => {
                Some((f.clone(), self.reflect.field_owner(f)?.clone()))
            }
            _ => None,
        }) {
            named.remove(&Storage::Param(f.clone()));
            expanded.insert(f);
            walk(&of, named);
        }
    }

    /// The storage behind type parameter `t` of a callee instantiated by `sub`: what the
    /// handles its type argument holds reach (`handle_storage`). Code that sees a value only
    /// as a `t` writes region storage through nothing else: raw storage the value owns it can
    /// reach only through a borrow of the value, which its footprint carries.
    pub(super) fn param_storage(&self, sub: &[(String, Ty)], t: &str) -> BTreeSet<Storage> {
        let mut out = BTreeSet::new();
        if let Some((_, a)) = sub.iter().find(|(n, _)| n == t) {
            self.idx
                .handle_storage(a, self.scope.tparams.tps(), &mut out);
        }
        out
    }

    /// What each argument of `a` reaches as it is handed on through references its type does
    /// not show (R-Spawn clause 15): the region storage of every node its origins reach (a
    /// borrow's referent, a closure's captures, `*self` all its fields' types name, since no
    /// handing check reads a `with`'s arguments, decision 8266), whichever borrow position
    /// points there (`origin_regions`, `hidden`); `pair_hidden` narrows it.
    fn hidden_regions(&self, ctx: &Ctx, flow: &Flow, a: &Args) -> Vec<BTreeSet<Storage>> {
        (a.tys.iter().zip(&a.origins))
            .map(|(t, o)| {
                let mut out = BTreeSet::new();
                self.origin_regions(ctx, flow, (t, o), true, &mut out);
                out
            })
            .collect()
    }

    /// `hidden`, each argument's reach (`hidden_regions`), narrowed to what the references its
    /// parameter's type `at(i)` holds, as the call hands it, may point at (R-Spawn clause 15):
    /// every position of that type hiding a reference points only at places of its pointees
    /// (`position_pointees`), so the argument hands there of each type its origins reach the
    /// regions that type holds such a place in (`paired_storage`), and `*self`'s whole. An
    /// argument whose type is unknown (`None`) or whose pointees are keeps its whole reach.
    fn pair_hidden(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        a: &Args,
        at: &dyn Fn(usize) -> Option<Ty>,
        hidden: &mut [BTreeSet<Storage>],
    ) {
        let args = a.tys.iter().zip(&a.origins).zip(hidden.iter_mut());
        for (i, ((t, o), h)) in args.enumerate() {
            if h.is_empty() {
                continue;
            }
            let Some(pointees) = at(i).and_then(|p| self.position_pointees(&p)) else {
                continue;
            };
            let mut paired = BTreeSet::new();
            let all = (true, &NO_NODES);
            self.origin_types(ctx, flow, (t, o), all, &mut |t, valued| match valued {
                true => self.paired_storage(t, &pointees, &mut FxSet::default(), &mut paired),
                false => self.storage_regions(t, &mut paired),
            });
            *h = paired;
        }
    }

    /// The types a position of type `p` may point at (R-Spawn clause 15): the pointee of every
    /// borrow anywhere in it, through borrows and handles. `None` where its references are not
    /// all borrows of sized types (a callback, a boxed closure, a `Slots` table, a borrow of a
    /// slice or of bytes) or where it names a type parameter whose values may hold a borrow its
    /// type does not show: only `owned` ones of the code being checked.
    fn position_pointees(&self, p: &Ty) -> Option<Vec<Ty>> {
        let mut named = Vec::new();
        super::tywalk::ty_params(p, &mut named);
        let owned =
            |n: &String| (self.scope.tparams.iter()).any(|tp| tp.bound.owned && tp.name == *n);
        if !named.iter().all(owned) {
            return None;
        }
        let mut out = Vec::new();
        self.pointees_in(p, &mut FxSet::default(), &mut out)
            .then_some(out)
    }

    /// `position_pointees`' walk: false where a reference of `t` is not a borrow of a sized type.
    fn pointees_in(&self, t: &Ty, seen: &mut FxSet<Ty>, out: &mut Vec<Ty>) -> bool {
        match t {
            Ty::Borrow(_, u, _) => {
                if matches!(**u, Ty::Slice(..)) {
                    return false;
                }
                if !out.contains(u) {
                    out.push((**u).clone());
                }
                self.pointees_in(u, seen, out)
            }
            Ty::Fn(_) | Ty::Dyn(..) | Ty::Slots(..) | Ty::NewSlots => false,
            Ty::Boxed(_, u)
            | Ty::RRef(_, u)
            | Ty::Ptr(_, u)
            | Ty::Slice(u)
            | Ty::Gen(_, u)
            | Ty::Rc(_, _, u)
            | Ty::Mutex(u)
            | Ty::Atomic(u)
            | Ty::Array(_, u)
            | Ty::Cont(u, _)
            | Ty::Queue(u, _) => self.pointees_in(u, seen, out),
            Ty::Named(n, home, args) => {
                if !seen.insert(self.idx.once(t)) {
                    return true;
                }
                (self.idx.fields_homed(n, home.as_deref(), args))
                    .unwrap_or_default()
                    .iter()
                    .all(|f| self.pointees_in(f, seen, out))
            }
            plain_ty!()
            | Ty::NewQueue
            | Ty::Fd
            | Ty::Group
            | Ty::Answer(_)
            | Ty::Owner(..)
            | Ty::Mem(_)
            | Ty::Param(_) => true,
        }
    }

    /// The storage a value of type `t` reaches through handles whose payload holds a place
    /// one of `pointees` may be (`holds_place`), and every storage it reaches otherwise
    /// (`storage_regions`): raw storage, a region owner's, a type parameter's. A borrow into a
    /// region's storage points at a part of an allocation there, which a handle's payload type
    /// shows; a part behind a borrow or another handle in it is storage elsewhere.
    fn paired_storage(
        &self,
        t: &Ty,
        pointees: &[Ty],
        seen: &mut FxSet<Ty>,
        out: &mut BTreeSet<Storage>,
    ) {
        match t {
            Ty::RRef(r, u) | Ty::Gen(r, u) | Ty::Rc(_, r, u) => {
                if self.holds_place(u, pointees, &mut FxSet::default()) {
                    out.insert(Storage::Region(r.clone()));
                }
                self.paired_storage(u, pointees, seen, out);
            }
            Ty::Boxed(_, u) | Ty::Borrow(_, u, _) | Ty::Mutex(u) | Ty::Array(_, u) => {
                self.paired_storage(u, pointees, seen, out)
            }
            Ty::Named(n, home, args) => {
                if !seen.insert(self.idx.once(t)) {
                    return;
                }
                for f in (self.idx.fields_homed(n, home.as_deref(), args)).unwrap_or_default() {
                    self.paired_storage(&f, pointees, seen, out);
                }
            }
            scalar_ty!()
            | Ty::Ptr(..)
            | Ty::Slice(..)
            | Ty::Mem(_)
            | Ty::Owner(..)
            | Ty::Param(_)
            | Ty::Fn(_)
            | Ty::Dyn(..)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Atomic(_)
            | Ty::Slots(..) => self.storage_regions(t, out),
        }
    }

    /// Whether an allocation of type `v` holds a place one of `pointees` may be: `v` or a part
    /// of it in place (a field, a variant's payload, an element, a box's or a `Mutex`'s
    /// contents), never what a borrow or handle in it points at. A part whose contents its type
    /// does not show (a type parameter's value, a callback, a boxed closure's captures, a
    /// continuation, an owner) may hold any.
    pub(super) fn holds_place(&self, v: &Ty, pointees: &[Ty], seen: &mut FxSet<Ty>) -> bool {
        let declared =
            |n: &str| self.idx.struct_decl(n).is_some() || self.idx.enum_decl(n).is_some();
        if pointees.iter().any(|u| may_be(u, v, &declared)) {
            return true;
        }
        match v {
            Ty::Named(n, home, args) => {
                seen.insert(self.idx.once(v))
                    && (self.idx.fields_homed(n, home.as_deref(), args))
                        .unwrap_or_default()
                        .iter()
                        .any(|f| self.holds_place(f, pointees, seen))
            }
            Ty::Boxed(_, u) | Ty::Mutex(u) | Ty::Atomic(u) | Ty::Array(_, u) => {
                self.holds_place(u, pointees, seen)
            }
            Ty::Param(_)
            | Ty::Fn(_)
            | Ty::Dyn(..)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::NewQueue
            | Ty::Slots(..)
            | Ty::NewSlots
            | Ty::Owner(..)
            | Ty::Answer(_)
            | Ty::Error => true,
            Ty::Unit
            | Ty::Int
            | Ty::Bool
            | Ty::Char
            | Ty::Str
            | Ty::Never
            | Ty::Fd
            | Ty::Group
            | Ty::Borrow(..)
            | Ty::RRef(..)
            | Ty::Ptr(..)
            | Ty::Mem(_)
            | Ty::Slice(..)
            | Ty::Gen(..)
            | Ty::Rc(..)
            | Ty::Waker
            | Ty::Fixed(_)
            | Ty::Float(_)
            | Ty::Simd(..)
            | Ty::Mask(..) => false,
        }
    }

    /// The storage the arguments hand code writing `g` at the positions of their parameters'
    /// declared types (under their unit's type parameters) that do not name `g`
    /// (`Index::unnamed`): what each such position's type names, as `here_of` reads it here,
    /// and, for an argument with a position `hides` says holds a reference its type does not
    /// show (parameter index, position type), what that argument reaches so (`hidden`,
    /// `hidden_regions`). R-Spawn clause 15.
    fn unnamed_reach(
        &self,
        g: &Storage,
        (pts, tps, binders): (&[&Ty], TParams<'_>, bool),
        (here_of, hides): PositionTests<'_>,
        hidden: &[BTreeSet<Storage>],
    ) -> BTreeSet<Storage> {
        let mut out = BTreeSet::new();
        let mut positions = Vec::new();
        // In this code's own types (`binders`) a field binder's storage is its reflected
        // type's, as `declared_puts` reads the writes.
        let walk = |t: &Ty, out: &mut BTreeSet<Storage>| self.idx.position_storage(t, tps, out);
        let expand = |named: &mut BTreeSet<Storage>| {
            if binders {
                self.expand_binders(named, &walk);
            }
        };
        for (i, (t, h)) in pts.iter().zip(hidden).enumerate() {
            positions.clear();
            self.idx.unnamed(t, tps, g, &expand, &mut positions);
            let mut hidden = Hides::Nothing;
            for (p, named) in &positions {
                named.iter().for_each(|s| out.extend(here_of(s)));
                hidden = hidden.max(hides(i, p));
            }
            match hidden {
                Hides::Nothing => {}
                Hides::Regions => out.extend(
                    (h.iter())
                        .filter(|s| !matches!(s, Storage::Param(_)))
                        .cloned(),
                ),
                Hides::All => out.extend(h.iter().cloned()),
            }
        }
        out
    }

    /// The parts of effect instance `effect<args>` through which an instance supplied for it
    /// hands the code receiving it values (R-Spawn clause 15): each op's result, what the
    /// clause may store through an `&mut` (or interior-mutable storage) it is handed, and what
    /// it may pass the code it is handed (`code_parts`), in the terms of the receiving code
    /// (`tps`). An op parameter typed by a type parameter is one with `opaque` alone: what a
    /// clause stores behind the value it is handed there, the value's type already names.
    pub(super) fn cap_positions(
        &self,
        (effect, args): (&str, &[Ty]),
        tps: TParams<'_>,
        opaque: bool,
        out: &mut Vec<Ty>,
    ) {
        let Some(e) = self.idx.effect_decl(effect) else {
            return;
        };
        let sub = subst_for(&e.tparams, args);
        for op in &e.ops {
            out.push(op.ret.subst_ty(&sub));
            for p in &op.params {
                let t = p.ty.subst_ty(&sub);
                match &t {
                    Ty::Borrow(Mutability::Mut, u, _) => out.push((**u).clone()),
                    Ty::Param(_) if !opaque => {}
                    t if self.idx.has_mut_borrow_with(t, tps) => out.push(t.clone()),
                    _ => {}
                }
                self.code_parts(&t, out);
            }
        }
    }

    /// Whether code handed a value of type `t` may run, by it, code its supplier wrote: a
    /// callback, or the backing of an owner the value carries. A `dyn` box captures no handle
    /// (R-Dyn clause 3), so it writes no storage another value reaches.
    fn runs_in(&self, t: &Ty) -> bool {
        let carried = self.idx.carry(t);
        matches!(t, Ty::Fn(_)) || carried.held || carried.owned
    }

    /// The parts of effect instance `effect<args>` where a clause runs code it is handed: each
    /// op parameter that `runs_in`, a callback's as it is and an owner's as a borrow, since a
    /// clause may use whatever its state reaches around the run (R-Spawn clause 27). A `held`
    /// one it only makes a task, which runs where its handler resumes one: unseen code there.
    fn run_positions(&self, (effect, args): (&str, &[Ty]), out: &mut Vec<Ty>) {
        let Some(e) = self.idx.effect_decl(effect) else {
            return;
        };
        let sub = subst_for(&e.tparams, args);
        for p in (e.ops.iter().flat_map(|op| &op.params)).filter(|p| !p.held) {
            let t = p.ty.subst_ty(&sub);
            if self.runs_in(&t) {
                out.push(match t {
                    Ty::Fn(_) => t,
                    t => Ty::Borrow(Mutability::Shared, Box::new(t), None),
                });
            }
        }
    }

    /// The storage the instance of `c`, supplied here, reaches as far as the code receiving it
    /// may meet it (R-Spawn clause 25): what the parts of its effect name (`cap_positions`),
    /// and all its state reaches where a part hides a borrow or its clauses run code they are
    /// handed (`run_positions`). A perform hands it to its own clause alone, which `runs`
    /// answers for by the arguments. Nothing is reached through a node of `past`.
    pub(super) fn instance_hands(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        c: &CapInfo,
        runs: Option<bool>,
        past: &BTreeSet<usize>,
    ) -> BTreeSet<Storage> {
        let mut out = BTreeSet::new();
        if runs == Some(false) {
            return out;
        }
        let reach = self.cap_reach(ctx, flow, c, past);
        if runs == Some(true) || reach.is_empty() {
            return reach;
        }
        let tps = self.scope.tparams.tps();
        let sig = (c.sig.effect.as_str(), &c.sig.args[..]);
        let mut parts = Vec::new();
        self.cap_positions(sig, tps, true, &mut parts);
        self.run_positions(sig, &mut parts);
        let own = c.sig.region.as_deref().unwrap_or(self.ambient_reg());
        for p in &parts {
            let mut named = BTreeSet::new();
            self.idx.position_storage(p, tps, &mut named);
            out.extend(
                named
                    .iter()
                    .map(|s| s.map_region(|r| if r == AMBIENT { own } else { r }.to_string())),
            );
            if self.concrete_borrow(p) || self.opens_tparam(p) {
                out.extend(reach.iter().cloned());
            }
        }
        out
    }

    /// What a clause handed a value of type `t` may pass the code `t` holds, through borrows,
    /// handles and payloads: the parameters of each callback and `dyn` box (R-Spawn clause 15).
    /// A struct or enum holding code is walked under no instance, so the whole value is a part
    /// (`concrete_borrow` reads its code). A type parameter or an answer is opaque to the code
    /// receiving the capability, which calls nothing through it; a continuation, its queue or
    /// table is foreign to the clause, which resumes none (R-ContCapture); a region owner's
    /// values are reached only through handles.
    fn code_parts(&self, t: &Ty, out: &mut Vec<Ty>) {
        match t {
            Ty::Fn(cb) | Ty::Dyn(_, _, _, cb) => out.extend(cb.params.iter().cloned()),
            Ty::Borrow(_, u, _)
            | Ty::Boxed(_, u)
            | Ty::RRef(_, u)
            | Ty::Ptr(_, u)
            | Ty::Slice(u)
            | Ty::Gen(_, u)
            | Ty::Rc(_, _, u)
            | Ty::Mutex(u)
            | Ty::Array(_, u) => self.code_parts(u, out),
            Ty::Named(..) => {
                if self.idx.holds_code(t) {
                    out.push(t.clone());
                }
            }
            Ty::Error => out.push(t.clone()),
            Ty::Param(_)
            | Ty::Answer(_)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Slots(..)
            | Ty::NewQueue
            | Ty::NewSlots
            | Ty::Owner(..)
            | Ty::Unit
            | Ty::Int
            | Ty::Bool
            | Ty::Char
            | Ty::Str
            | Ty::Never
            | Ty::Mem(_)
            | Ty::Waker
            | Ty::Fd
            | Ty::Group
            | Ty::Atomic(_)
            | Ty::Fixed(_)
            | Ty::Float(_)
            | Ty::Simd(..)
            | Ty::Mask(..) => {}
        }
    }

    /// R-Spawn clause 15 at a `with` of `h`, whose type parameters `sub` and region parameters
    /// `regions` instantiate, as at a call: its code is checked once, generic in them, and may
    /// share with a cross-thread child what it sees apart from the storage it writes. Its
    /// writes are those its `facts` publish and those of the glue it runs at a type parameter
    /// (`glue`, as `glue_puts` gives them). Its positions are its fields (`args`), what its
    /// Δ_inst capabilities (`inst`) hand it, and its ops' parameters, by their types alone: what
    /// an argument hands past its type is the perform's to judge. What a field's type names,
    /// `*self` reaches in the handler's own code (`self_regions`), which judges it where it
    /// hands a field on: a field counts against it only where a child may hold the field, which
    /// a handler given no capability never starts (R-NoAmbient).
    pub(super) fn install_handing(
        &mut self,
        (ctx, flow): (&mut Ctx, &Flow),
        (h, facts): (&HandlerDecl, &WithFacts),
        (sub, regions): (&[(String, Ty)], &BTreeMap<String, String>),
        (args, inst): (&Args, &[CapInfo]),
        glue: Vec<(Storage, BTreeSet<Storage>)>,
        span: Span,
    ) {
        let ambient = self.ambient_reg().to_string();
        let here = |r: &str| match regions.get(r) {
            Some(here) => here.clone(),
            // Nothing fixed the instance's `_`: it is this code's (R-Home clause 8).
            None if r == AMBIENT => ambient.clone(),
            None => r.to_string(),
        };
        let published = facts.fin.iter().flat_map(|(_, _, puts)| puts);
        let written: BTreeSet<&Storage> = (facts.puts.values().flatten().chain(published))
            .filter(|g| g.region() != Some(SELF_REGION))
            .collect();
        let puts: Vec<(Storage, BTreeSet<Storage>)> = (written.into_iter())
            .map(|g| {
                let at = match g {
                    Storage::Param(t) => self.param_storage(sub, t),
                    Storage::Region(_) | Storage::Allocator(_) => {
                        BTreeSet::from([g.map_region(here)])
                    }
                };
                (g.clone(), at)
            })
            .chain(glue)
            .filter(|(_, at)| !at.is_empty())
            .collect();
        if !facts.beside_tasks.is_empty() {
            let ran = Ran {
                who: &h.name,
                got: inst,
                tys: &args.tys,
                origins: &args.origins,
                code: CodeArgs::default(),
            };
            let beside = beside_at(&facts.beside_tasks, |s| match s {
                Storage::Param(t) => self.param_storage(sub, t),
                Storage::Region(_) | Storage::Allocator(_) => BTreeSet::from([s.map_region(here)]),
            });
            self.entered_beside((ctx, flow), ran, beside, span);
        }
        if puts.is_empty() {
            return;
        }
        let own: TParams<'_> = (&h.tparams[..]).into();
        let mut handed = self.hidden_regions(ctx, flow, args);
        let at = |i: usize| {
            let p = h.fields.get(i)?.ty.map_regions(&|r| here(r));
            Some(p.subst_ty(sub))
        };
        self.pair_hidden(ctx, flow, args, &at, &mut handed);
        let mut pts: Vec<Ty> = h.fields.iter().map(|p| p.ty.clone()).collect();
        for (p, c) in h.caps.iter().zip(inst) {
            let reach = self.cap_reach(ctx, flow, c, &NO_NODES);
            if reach.is_empty() {
                continue;
            }
            let mut parts = Vec::new();
            let args = self.cap_param_args(p, &[]);
            self.cap_positions((&p.effect, &args), own, true, &mut parts);
            self.run_positions((&p.effect, &args), &mut parts);
            handed.extend(parts.iter().map(|_| reach.clone()));
            pts.extend(parts);
        }
        let args = h.effect_args.iter().map(|(t, _)| t.clone()).collect();
        let args = self.effect_args(&h.effect, args);
        for cl in &h.clauses {
            let op = self.op_subst(&h.effect, &args, &cl.op);
            pts.extend(op.into_iter().flat_map(|op| op.params).map(|p| p.ty));
        }
        handed.resize(pts.len(), BTreeSet::new());
        let pts: Vec<&Ty> = pts.iter().collect();
        let tps = self.scope.tparams.tps();
        let here_of = |s: &Storage| {
            let mut out = BTreeSet::new();
            match s {
                Storage::Param(t) => {
                    if let Some((_, a)) = sub.iter().find(|(n, _)| n == t) {
                        self.idx.storage_regions(a, tps, &mut out);
                    }
                }
                Storage::Region(_) | Storage::Allocator(_) => {
                    out.insert(s.map_region(here));
                }
            }
            out
        };
        let hides = |_: usize, p: &Ty| self.position_hides(sub, p);
        let mut in_self = BTreeSet::new();
        if h.caps.is_empty() {
            for f in &h.fields {
                self.idx.storage_regions(&f.ty, own, &mut in_self);
            }
        }
        let judged: Vec<_> = (puts.iter())
            .map(|(g, at)| {
                let from = if in_self.contains(g) {
                    h.fields.len()
                } else {
                    0
                };
                let declared = (&pts[from..], own, false);
                let unnamed = self.unnamed_reach(g, declared, (&here_of, &hides), &handed[from..]);
                (g, at, unnamed)
            })
            .collect();
        // No write lands here: the handler's code writes at each perform, call or `with`
        // handed the instance (R-Spawn clause 13).
        for (g, at, unnamed) in judged {
            self.unnamed_handed((g, at, &unnamed), (&h.name, "handler"), span);
        }
    }

    /// What a position of declared type `p` in a unit whose type parameters `sub` instantiates
    /// hides (R-Spawn clause 15): a reference its type does not show where its type,
    /// instantiated here, has a concrete borrow position. A caller's type parameter not `owned`
    /// hides the region storage its argument reaches (a value the caller made from a view): the
    /// storage behind the caller's own type parameters is the caller's caller's to judge, where
    /// it is instantiated.
    fn position_hides(&self, sub: &[(String, Ty)], p: &Ty) -> Hides {
        if self.concrete_borrow(p) {
            return Hides::All;
        }
        let mut named = Vec::new();
        super::tywalk::ty_params(p, &mut named);
        let mut hides = Hides::Nothing;
        for (_, a) in sub.iter().filter(|(n, _)| named.contains(n)) {
            if self.concrete_borrow(a) {
                return Hides::All;
            }
            if self.opens_tparam(a) {
                hides = Hides::Regions;
            }
        }
        hides
    }

    /// R-Spawn clause 15: code `name` (a `kind`: callee or handler) writes `g`, in its own
    /// terms, which is `here`, and `unnamed` is what the arguments hand it at positions not
    /// naming `g` (`unnamed_reach`): the code sees that as storage apart from what it writes,
    /// so the two may not meet.
    fn unnamed_handed<'a>(
        &mut self,
        (g, here, unnamed): (
            &Storage,
            impl IntoIterator<Item = &'a Storage>,
            &BTreeSet<Storage>,
        ),
        (name, kind): (&str, &str),
        span: Span,
    ) {
        let Some(r) = here.into_iter().find(|r| unnamed.contains(*r)) else {
            return;
        };
        let what = match g {
            Storage::Param(t) => format!("the storage behind its `{t}`'s values"),
            Storage::Region(r) => format!("the storage of its region `{r}`"),
            Storage::Allocator(r) => format!("the allocator of its region `{r}`"),
        };
        let msg = match g {
            // An `f"…"` in generic code: its text and its holes are parts of one value, and no
            // thread is in sight.
            Storage::Param(_) if name == "fmt" => format!(
                "`fmt` writes {what}, and another part of the value it is called on may reach that storage: its code is checked taking the parts for apart; format them one after the other (`x.fmt(); put_str(\", \")`), not as one `f\"…\"`"
            ),
            _ => format!(
                "`{name}` writes {what}, and an argument hands it region `{r}` at a position whose type does not name that storage: the {kind} sees them as distinct, and may share one with a cross-thread child while writing the other"
            ),
        };
        self.err(Rule::Spawn, span, msg);
    }

    /// The region storage a supplied capability's instance state reaches here, which it may
    /// hand at the parts `cap_positions` reads: what its instance node reaches now (the
    /// arguments of its `with`, and what its fields gained wherever it was entered). A
    /// capability this code received, or a Δ_inst capability in a clause, depends on what
    /// installed it only for its lifetime (R-Loan clause 27): the code supplying it as an
    /// instance is judged against the writes this code's summary publishes. A holder node it
    /// reaches whose payload can hold a borrow may come to borrow any storage while the
    /// instance lives, by a store this point does not see (R-Store clause 2, decision 14879):
    /// so it reaches every region bound here. Nothing is reached through a node of `past`.
    pub(super) fn cap_reach(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        c: &CapInfo,
        past: &BTreeSet<usize>,
    ) -> BTreeSet<Storage> {
        let mut out = BTreeSet::new();
        if let Some(n) = c.node
            && c.handler.is_some()
            && !ctx.delta_nodes.contains(&n)
        {
            let origins = BTreeSet::from([n]);
            self.reach_past(ctx, flow, (&origins, past), &mut out);
            let open_holder = (flow.reach(&origins).into_iter()).any(|x| self.open_holder(ctx, x));
            if open_holder {
                let bound = (0..ctx.locals.len()).filter(|&id| ctx.is_region_binder(id));
                out.extend(bound.filter_map(|id| {
                    (ctx.locals[id].region.as_ref()).map(|r| Storage::Region(r.name().to_string()))
                }));
            }
        }
        out
    }

    /// The region storage `origins` reach, through no node of `past`: by the types of what they
    /// reach, and by the handles the state of each instance among it holds, which a node this
    /// code received does not say (`CapInfo::names`).
    fn reach_past(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (origins, past): (&BTreeSet<usize>, &BTreeSet<usize>),
        out: &mut BTreeSet<Storage>,
    ) {
        let reads = (true, past);
        self.origin_types(ctx, flow, (&Ty::Unit, origins), reads, &mut |t, _| {
            self.storage_regions(t, out)
        });
        let entered = flow.reach_but(origins, past);
        for (_, c) in ctx.scope_caps() {
            if c.node.is_some_and(|n| entered.contains(&n)) {
                for t in c.fields.iter() {
                    (self.idx).handle_storage(t, self.scope.tparams.tps(), out);
                }
            }
        }
    }

    /// Whether node `x` is or holds a mutex payload that can hold a borrow, by node or by type
    /// (decision 15321): a holder node, or storage whose type holds such a mutex in place
    /// (its unlent `Lock` positions, under a handle or not), whatever made
    /// the mutex: a callee's result, a parameter, a move into an arena.
    pub(super) fn open_holder(&self, ctx: &Ctx, x: usize) -> bool {
        let l = &ctx.locals[x];
        let st = match (l.kind, l.ty()) {
            (LocalKind::Holder, Ty::Mutex(p)) => return self.carries_borrow(p),
            (LocalKind::Referent, Ty::Borrow(_, t, _)) => &**t,
            (
                LocalKind::Var(_)
                | LocalKind::SelfField { .. }
                | LocalKind::Element
                | LocalKind::Pending,
                t,
            ) => t,
            _ => return false,
        };
        (self.holder_positions(st).list.iter())
            .any(|p| p.kind == PosKind::Lock && !p.lent && self.carries_borrow(&p.ty))
    }

    /// Whether `t` names a type parameter of the code being checked that is not bounded
    /// `owned`, whose values may hold a borrow its type does not show.
    fn opens_tparam(&self, t: &Ty) -> bool {
        let mut named = Vec::new();
        super::tywalk::ty_params(t, &mut named);
        (self.scope.tparams.iter()).any(|tp| !tp.bound.owned && named.contains(&tp.name))
    }

    /// Whether a value of type `t` holds a borrow of its own, one its type shows rather than a
    /// type parameter's value: a borrow, a view, a `fn` or marked `dyn` value or a `Slots`
    /// table (`borrow_positions`). An owner's region is what its type shows
    /// (`Index::position_storage`).
    pub(super) fn concrete_borrow(&self, t: &Ty) -> bool {
        let mut positions = Vec::new();
        self.borrow_positions(t, &mut positions);
        positions.iter().any(|p| !matches!(p, Ty::Owner(..)))
    }

    /// The `&mut` captures closure `c`, a value holding `origins`, writes through and that keep
    /// their variant nodes where it runs (R-ShapeStable clause 13): each pointing at storage that
    /// holds no borrow and that nothing else the body names reaches, where what the body
    /// performs on and calls changes no captured shape either (`ClosureSig::keeps_shapes`).
    /// The body's own check is no witness against another capture: it keeps a borrow made
    /// beside its writer (decision 15300), which a second run finds changed.
    pub(super) fn capture_writers(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        c: Option<&ClosureSig>,
        origins: &BTreeSet<usize>,
    ) -> Vec<usize> {
        let Some(c) = c.filter(|c| c.keeps_shapes) else {
            return Vec::new();
        };
        let named: Vec<usize> = (origins.iter().copied())
            .filter(|&x| {
                let l = &ctx.locals[x];
                matches!(l.kind, LocalKind::Var(_) | LocalKind::SelfField { .. })
                    && c.captured.iter().any(|(n, _)| *n == l.name)
            })
            .collect();
        // The storage a capture is or reaches, whatever it reaches it by.
        let storage = |x: usize| -> BTreeSet<usize> {
            (flow.reach(flow.origins(x)).into_iter().chain([x]))
                .filter(|&n| {
                    !matches!(
                        ctx.locals[n].kind,
                        LocalKind::Loan
                            | LocalKind::Variant
                            | LocalKind::Replaced
                            | LocalKind::Generation
                    )
                })
                .collect()
        };
        (named.iter().copied())
            .filter(|&w| {
                matches!(ctx.locals[w].ty(),
                    Ty::Borrow(Mutability::Mut, t, _) if !self.carries_borrow(t))
                    && (named.iter()).all(|&x| x == w || storage(x).is_disjoint(&storage(w)))
            })
            .collect()
    }

    /// Code run here writes the storage `puts` names in its own terms, each with the storage it
    /// is here and what the arguments hand it at positions not naming it (`unnamed_handed`).
    /// The writes are this code's (R-Spawn clause 13).
    fn write_puts<'a, H>(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        puts: impl IntoIterator<Item = (&'a Storage, H, BTreeSet<Storage>)>,
        callee: &str,
        span: Span,
    ) where
        H: IntoIterator<Item = &'a Storage> + Clone,
    {
        for (g, here, unnamed) in puts {
            self.unnamed_handed((g, here.clone(), &unnamed), (callee, "callee"), span);
            for r in here {
                self.region_write(ctx, flow, r.clone(), span);
            }
        }
    }

    pub(super) fn check_perform(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (cap, op, site): (&str, &str, ExprId),
        args: &[Expr],
        span: Span,
    ) -> ExprInfo {
        let Some(info) = self.lookup_cap(ctx, cap, span).cloned() else {
            return ExprInfo::of(Ty::Error);
        };
        // A `resize` clause forwards the block it is lent only to an `Alloc`'s `resize`, whose
        // clause is held to the same (R-UnsafeScope clause 3; `lent_misuses` admits the
        // perform by its op's name).
        if let Some(m) = ctx.clause.as_ref().and_then(|c| c.lent.as_deref())
            && ctx.unsafe_depth == 0
            && op == RESIZE_OP
            && matches!(args.first().map(|a| &a.kind), Some(ExprKind::Var(x)) if x == m)
            && !self.idx.includes(&info.sig.effect, Role::Alloc.effect())
        {
            self.err(Rule::UnsafeScope, args[0].span, lent_msg(m));
        }
        if info.sig.role == Role::Lock {
            return self.check_with_lock(ctx, flow, &info, cap, op, args, span);
        }
        let Some(mut decl) = self.op_subst(&info.sig.effect, &info.sig.args, op) else {
            let msg = format!("effect `{}` has no op `{op}`", info.sig.key());
            self.err(Rule::Name, span, msg);
            return ExprInfo::of(Ty::Error);
        };
        // The op signature's `_` is the instance's region, which the capability carries (an
        // allocator's: the region it serves).
        if let Some(r) = info.sig.region.as_deref() {
            let inst = |x: &str| {
                if x == AMBIENT {
                    r.to_string()
                } else {
                    x.to_string()
                }
            };
            for p in &mut decl.params {
                p.ty = p.ty.map_regions(&inst);
            }
            decl.ret = decl.ret.map_regions(&inst);
        }
        let pts: Vec<Ty> = decl.params.iter().map(|p| p.ty.clone()).collect();
        let what = format!("`{op}`");
        let held = info.node.as_slice();
        // What its result and stores may borrow: its handler's, where the instance is known here,
        // else any handler's. What a clause stores through a parameter borrows another argument
        // only where the op declares that one `keep` (R-HandOut clause 4): the declaration says so
        // for every handler.
        let trait_row = self
            .idx
            .is_trait_effect(&info.sig.effect)
            .then_some(&info.sig.row);
        let provider = match &info.results {
            Some(m) => OpProvider::Known(m),
            None => OpProvider::Any(trait_row),
        };
        let mut result = self.declared_result(provider, &info.sig.effect, &decl);
        // A canonical clause's trait capability is a canonical installation: its handler has no
        // fields (R-Canon clause 1), and a stateless trait's holds nothing (clause 10), so its
        // results borrow neither a state nor, for a stateless trait, what it depends on.
        if info.canon_nested {
            result.state = false;
            result.deps &= !self.stateless(&info.sig.effect);
        }
        let crosses = result.args;
        // A `held` parameter of this clause handed on is a forward, or R-Held (clause 1).
        let forwards = self.held_forwards(ctx, &info, &decl.params, args);
        // Only a `cross` handler's clause makes a `held` argument a task, which it then must
        // (R-Held clause 1): only there may a literal move captures into it.
        let mark = self.held_lits.len();
        let cross = info.sig.attrs.dispatch == Dispatch::Cross;
        self.held_lits.extend(
            (decl.params.iter().zip(args))
                .filter(|(p, a)| cross && p.held && matches!(a.kind, ExprKind::Closure { .. }))
                .map(|(_, a)| a.id),
        );
        // Its `held` arguments made tasks of here, whose copies the perform's later arguments
        // may not end (`AtLiteral::copies`).
        let spots = self.held_spots.len();
        self.held_spots.extend(
            (decl.params.iter().zip(args).zip(&forwards))
                .filter(|((p, _), fwd)| p.held && !**fwd)
                .map(|((_, a), _)| a.id),
        );
        // An `&mut` argument the clause cannot keep is written only during the perform, as a
        // call's (`transient_mut_arg`): its place's terms die at the perform, not for good, so
        // the op's result facts may read them (R-EnsureFact clause 7).
        let mut seen = Vec::new();
        for t in pts.iter().chain([&decl.ret]) {
            super::tywalk::ty_params(t, &mut seen);
        }
        let ret = (&decl.ret, &decl.ret, &seen[..]);
        let transient = self.transient_mut_arg((&decl.params, &pts), ret, args);
        if let Some(t) = transient {
            ctx.call_args.entry(t.id).or_default().transient = true;
        }
        // An argument for a parameter of type `Group` may be one (R-Held clause 11).
        let groups = (pts.iter().zip(args)).filter(|(t, _)| **t == Ty::Group);
        self.group_spots.extend(groups.map(|(_, a)| a.id));
        // An op's clause may make what it gives a callback, which no signature says.
        let apart: Vec<bool> = (decl.params.iter().zip(&pts))
            .map(|(p, t)| self.runs_apart(t, p.held, !declared::fn_caps(Some(p)).is_empty()))
            .collect();
        // A `held` argument the clause only makes a task (R-Held clause 1).
        let runs = (decl.params.iter().zip(&pts)).any(|(p, t)| !p.held && self.runs_in(t));
        let seen = match runs {
            true => self.state_seen(&info, op, pts.len()),
            false => Vec::new(),
        };
        let mut a = self.check_args_footed(
            ctx,
            flow,
            (&pts, &[], &[]),
            (
                ArgTypes::Checked,
                Seed {
                    ensures: !decl.ensures.is_empty(),
                    perform: Some((runs, &seen)),
                    apart: &apart,
                    ..Seed::NONE
                },
            ),
            args,
            span,
            &what,
            held,
        );
        self.held_lits.truncate(mark);
        self.held_spots.truncate(spots);
        // The op's result facts, as a callee's (R-EnsureFact clause 7).
        let promise = self.op_promise(&info.sig.effect, &decl);
        let ensured = self.ensured_at_call(ctx, flow, &promise, (args, &a.lens));
        // The clause's body is unseen here: it writes what the op's parameter types name
        // through handles (R-Spawn clause 22), and what its instance's state holds; each
        // parameter sees the storage its type reaches, raw storage too, as it is handed on.
        let puts = self.declared_puts(&pts, self.scope.tparams.tps());
        let handed = if puts.is_empty() {
            Vec::new()
        } else {
            let mut handed = self.hidden_regions(ctx, flow, &a);
            // The op's parameter types, instantiated, are this code's.
            self.pair_hidden(ctx, flow, &a, &|i| pts.get(i).cloned(), &mut handed);
            handed
        };
        if crosses {
            a.locks = true;
            self.cross_args(ctx, flow, &a, &[], span);
        }
        let writes = !puts.is_empty();
        let call = ((held, writes), (args, &a.tys[..]));
        self.forget_call(ctx, flow, call, (&a.closures, &a.origins), (&[], &[]));
        // The clause, unseen here, may allocate through or release an owner an argument is,
        // holds or borrows, behind a borrow too, as the op's parameter type says (`may_carry`):
        // it enters the backings the argument brings (R-Owner clause 9, R-BoundSupply clause
        // 2) and writes what they write (decision 16578). Only a parameter given an
        // argument brings one: past a wrong count (W-Arity, reported above) the per-argument
        // facts end before the parameters.
        let entered: Vec<usize> = (pts.iter().zip(args).enumerate())
            .filter(|(_, (t, _))| self.idx.may_carry(t))
            .map(|(i, _)| i)
            .collect();
        self.arg_backings_write(ctx, flow, &entered, a.parts(), span);
        // The op's parameter types are this code's: each position's storage is its own, and a
        // type parameter in it this code's own.
        let declared: Vec<&Ty> = pts.iter().collect();
        let declared = (&declared[..], self.scope.tparams.tps(), true);
        let same = |s: &Storage| BTreeSet::from([s.clone()]);
        let hides = |i: usize, p: &Ty| {
            if quiet_callback(&decl.params[i].ty, decl.params[i].held) {
                Hides::Nothing
            } else if self.concrete_borrow(p) {
                Hides::All
            } else if self.opens_tparam(p) {
                Hides::Regions
            } else {
                Hides::Nothing
            }
        };
        let puts: Vec<_> = (puts.iter())
            .map(|g| {
                let unnamed = self.unnamed_reach(g, declared, (&same, &hides), &handed);
                (g, std::slice::from_ref(g), unnamed)
            })
            .collect();
        self.write_puts(ctx, flow, puts, op, span);
        if let Some(t) = transient {
            ctx.call_args.remove(&t.id);
        }
        let (mut eff, closures) = (std::mem::take(&mut a.eff), &a.closures);
        let unlent = self.unlent_params(&info.sig.effect, op);
        let mut origins: BTreeSet<usize> = match (decl.ret.declared_origins(), unlent) {
            (Some(declared), _) => {
                let mut set = BTreeSet::new();
                for (path, i, arg, ao) in declared_args(declared, &decl.params, args, &a.origins) {
                    let held = self.lends_held_only(&decl.ret, pts.get(i), Some(path));
                    let at = (arg, a.tys.get(i));
                    set.extend(self.eval_sig_origin_path(ctx, flow, path, at, (ao, held, false)));
                    // A clause may hand out a borrow into a shape the argument reaches, which
                    // ends where this code changes that shape (R-ShapeStable clause 7).
                    if let Some(Ty::Borrow(..)) = pts.get(i) {
                        set.extend(self.shape_of(ctx, ctx.storage_reach(flow, ao), false));
                    }
                }
                set
            }
            // A trait op's unlent result holds what a declared borrow argument's referent holds,
            // never the referent, and what any other argument holds (R-HandOut clause 7). The
            // declaration decides, not the instance: `x: T` at `T = &B` hands `x` itself.
            (None, Some(borrows)) => {
                let held = (borrows.iter().zip(&a.origins))
                    .flat_map(|(&b, o)| match b {
                        true => ctx.contents(flow, o),
                        false => o.clone(),
                    })
                    .collect();
                ctx.reach_handed(flow, &held)
            }
            // The clause reads through the borrows it is given as they are here (R-Escape
            // clause 1).
            (None, None) => self.pointed_at(ctx, flow, &decl.ret, (&pts, &a.origins)),
        };
        // The instance and what it depends on must still be owned (R-Escape), on this thread.
        self.perform_use(ctx, flow, &info, cap, span);
        // The clause may run a callback argument before it returns: its edges are taken here,
        // and a callback parameter passed on takes R-Edge's envelope here (R-Envelope).
        let mut taken = Eff::default();
        taken.calls.extend(ctx.callback_args(args));
        // A forwarded `held` parameter is no callback the clause runs: its task's edges are its
        // perform site's (R-Held clause 8).
        for (a, _) in args.iter().zip(&forwards).filter(|(_, f)| **f) {
            if let ExprKind::Var(x) = &a.kind
                && let Some(g) = ctx.callback_of(x)
            {
                taken.calls.remove(&g.to_string());
            }
        }
        // What the clause itself may run before it returns: a `held` argument never runs there,
        // since its clause only makes it a task (R-Held clause 1).
        let mut inline = Eff::default();
        inline.calls.extend(taken.calls.iter().cloned());
        let per_arg = &a.origins;
        for ((a, c), p) in args.iter().zip(closures).zip(&decl.params) {
            // What the clause calls a callback with, it was given or makes itself, unseen here.
            for g in ctx.callback_args(std::slice::from_ref(a)) {
                let n = declared::fn_caps(Some(p)).len();
                (eff.given).extend((0..n).map(|i| (g.clone(), i, None)));
                if n > 0 {
                    ctx.pin_callbacks([&g], &Pin::giving([&info]));
                }
            }
            // What the clause gives a closure, that one may give the callbacks it calls.
            if let Some(c) = c.as_deref().filter(|c| !c.cap_param_uids.is_empty()) {
                ctx.pin_callbacks(&c.eff.calls, &Pin::giving([&info]));
            }
            // Handed on as a task, a closure's own capability parameters are its executor's to
            // supply, which no signature says (R-Loan clause 31).
            if p.held && c.as_deref().is_some_and(ClosureSig::holds_own) {
                let msg = "this task holds a loan of one of its capability parameters where what it captures may enter that instance; what its executor supplies for it is not seen here";
                self.err(Rule::Loan, a.span, msg);
            }
            // A `held` argument runs later, under the handler's delimiter, as the `with` body
            // does: it may perform on the capability that runs it (R-Held).
            if !p.held {
                let what = format!("an argument of `{cap}.{op}`");
                let arg = (c.as_deref(), a);
                // A `tail` or `fallible` clause calls it where it was performed; any other where
                // the instance no longer handles its ops.
                let kind = info.sig.kinds.get(op).copied().unwrap_or(decl.kind);
                let elsewhere = !matches!(kind, Kind::Tail | Kind::Fallible);
                let to = (&info, elsewhere);
                self.reentry_arg(ctx, &mut eff, arg, to, (&what, span));
                if let Some(c) = c.as_deref().filter(|c| c.reads_holder()) {
                    let to = Holder {
                        who: &format!("`{cap}.{op}`"),
                        given: vec![&info],
                        own: Vec::new(),
                        own_made: (0..c.cap_param_uids.len()).collect(),
                        values: beside_closures(closures, per_arg),
                        // The instance may be of a handler that fixes its type arguments.
                        makes: true,
                    };
                    self.handed_on(ctx, flow, c, to, a.span, &mut eff);
                }
                let mut calls = c.as_deref().map_or_else(Vec::new, |c| c.opaque.clone());
                calls.extend(ctx.callback_args(std::slice::from_ref(a)));
                let code = (c.as_deref().map(|c| &c.eff), &calls[..]);
                let at = KeptAt { who: &what, span };
                self.keep_code(ctx, code, (&info, op), &at, &mut eff);
            }
            // A clause this site cannot see may call one declared to take no A edge as cleanup
            // (R-Envelope clauses 5, 11), where all it suspends on is.
            if let Ty::Fn(f) = &p.ty
                && (f.limit.as_ref()).is_some_and(|b| !self.idx.resolve_bound(b).edges.a)
            {
                taken
                    .cleanup_calls
                    .extend(ctx.callback_args(std::slice::from_ref(a)));
                if let Some(c) = c {
                    taken.cleanup_on.union(c.eff.susp_on.clone());
                    taken.cleanup_calls.union(c.eff.calls.clone());
                }
            }
            let Some(c) = c else { continue };
            if p.held {
                // A task takes edges only to the handler it is handed to, which stop at its
                // delimiter (R-Held clause 8): any other is reported where it arises in the task,
                // so the code handing it over takes none of them. A forwarded one is judged as a
                // plain task of each of its executors, not of the forwarder, whose clauses take
                // no edge.
                let execs: Vec<CapInfo> = match info.forwards.is_empty() {
                    true => vec![info.clone()],
                    false => (ctx.scope_caps().map(|(_, k)| k))
                        .filter(|k| info.forwards.contains(&k.uid))
                        .cloned()
                        .collect(),
                };
                let mut held = c.eff.clone();
                for k in &execs {
                    let others = (execs.iter()).filter(|o| o.uid != k.uid);
                    let eff = others.fold(c.eff.clone(), |e, o| e.without_level(o.level));
                    self.task_edges(ctx, k, &eff, a.span, None);
                    held = held.handed_task(k.level);
                    held.settle(k.uid);
                }
                taken.join_inside(held);
                // A callback parameter it calls runs in the task, whose edges this code cannot
                // see: they may go only to the executor (R-Held clause 8). The caller checks the
                // closure it supplies against the instance supplied for that capability
                // parameter; one this code installs itself the closure cannot name, so it takes
                // no edge there. A clause's callback has no caller to check it: none either.
                let mut pin = Pin::default();
                for k in &execs {
                    if ctx.unit_caps.contains(&k.uid) {
                        pin.tasks.insert(k.uid);
                    } else {
                        pin.task_local = true;
                    }
                }
                match ctx.clause.is_some() {
                    true => ctx.restrict_callbacks(&c.eff.calls, Edges::default()),
                    false => ctx.pin_callbacks(&c.eff.calls, &pin),
                }
            } else {
                taken.join_inside(c.eff.clone());
                inline.join_here(c.eff.clone());
            }
        }
        // A closure argument meets the op's parameter type: one written `fn(…) env B` is an
        // extent bounded by `B` entered here, whatever the clause writes (R-Envelope clause 12).
        for (((arg, c), p), o) in args.iter().zip(closures).zip(&decl.params).zip(&a.origins) {
            let who = format!("the callback passed for `{}` of `{cap}.{op}`", p.name);
            self.envelope_extent((ctx, flow), (&who, &p.ty), (c.as_deref(), o), arg);
        }
        let tasks = self.held_args(ctx, flow, &info, (&decl.params, &forwards), args, &a);
        let kind = info.sig.kinds.get(op).copied().unwrap_or(decl.kind);
        let mut here = self.op_eff(ctx, &info, op);
        self.record_inside(&taken, span);
        here.join_here(taken.clone());
        // An exclusive clause runs its callback arguments under the receiver loan: one that
        // reaches a scheduling point leaves the loan held there (R-Loan).
        if info.sig.attrs.recv == Recv::Excl && taken.sched {
            here.hold(info.uid, info.cause(Narrowing::Attr(BoundAttr::Shared)));
        }
        let what = format!("`{cap}.{op}`");
        // The clause holds its receiver while it runs (R-Loan clause 5), and may hand such an
        // argument on to an op of its Δ_inst, whose clause holds that receiver in turn: the
        // backing the argument brings may enter none of them then. Handler code handed the
        // owner as an op argument leaves that to the perform that handed it, whose capability
        // reaches every instance it may perform on; an owner it holds in a field was handed by
        // a `with`, which sees no perform, so where its type is one, its unseen backing meets
        // the hold here. Drop glue's is the destruction's to check (`Ctx::judges`).
        let held = CapInfo::lent(&info);
        for &i in &entered {
            let why = |how: &str| {
                format!(
                    "the clause of {what} holds its receiver, and that of each instance it may hand the argument on to, where the backing of an owner its argument {} brings runs, which {how}",
                    i + 1
                )
            };
            let o = &a.origins[i];
            let reached = flow.reach(o);
            let mut own = ctx.self_deps.iter().chain(ctx.self_backs.iter().flatten());
            let ours = !ctx.has_caller()
                && self.idx.carry(&a.tys[i]).held
                && own.any(|n| reached.contains(n));
            let lent = (&held, Hold::new(LoanOf::Reach, false), ours);
            self.backing_loan(ctx, flow, lent, o, &why, span, &mut here.loans);
        }
        let at = (self.at.map(Point::At), span, what.as_str());
        here.join(self.enter_arg_backings(ctx, flow, entered, a.parts(), at));
        // A borrow of the state of any instance this may enter (the capability's, and through
        // Δ_inst and the arguments' closures) would alias that clause's receiver (R-Loan). A
        // callback parameter the clause runs under its receiver loan is a scheduling point
        // too, whose code is unknown (R-Loan clause 7). The caller meets its own where it
        // supplies the closure (`Loans::calls`), so the summary holds the loan only where the
        // closures seen here reach one.
        let mut runs_callback = None;
        if info.sig.attrs.recv == Recv::Excl && !taken.sched && !taken.calls.is_empty() {
            let mut e = here.clone();
            e.hold(info.uid, info.cause(Narrowing::Attr(BoundAttr::Shared)));
            runs_callback = Some(e);
        }
        let entry = runs_callback.as_ref().unwrap_or(&here);
        let loans = self.entry_check(ctx, flow, entry, &a.origins, false, (span, &what));
        here.loans.join(loans);
        // What the clause may return or store through an `&mut` argument out of the instance,
        // its declared origins included (`declared_result`).
        let inst = ctx.op_deps(flow, &info, result);
        let parts = (&a.tys[..], &a.holders[..], &a.origins[..], &a.lent[..]);
        let performs = std::slice::from_ref(&info);
        self.clauses_store(ctx, flow, (&a.tys, &a.origins), performs, span);
        // The clause a `with` in view installed says what it stores so, but a trait bound's,
        // which stands for whichever is supplied.
        let known = (info.handler.as_deref().and_then(|h| self.idx.handler(h)))
            .filter(|h| h.foreign.is_none() && !self.idx.is_canon_bound(&h.name))
            .map(|h| self.handler_summary(h));
        let stores = |i: usize| {
            (known.as_ref()).is_none_or(|s| s.within.contains(&Some((op.to_string(), i))))
        };
        self.unseen_store(ctx, flow, parts, &stores, span);
        self.write_back(ctx, flow, parts, (&[], &inst), span);
        origins.extend(inst);
        // A clause that may be `terminal` runs its callback arguments under its halting frame,
        // where the termination restriction admits no edge and no `diverge` (R-Conform): a
        // closure argument's show here, and a callback parameter's divergence is its caller's,
        // which this perform cannot see. Elsewhere an exclusive clause calls them under the
        // receiver loan, so they may not suspend (R-Loan). A callback parameter passed on takes
        // the envelope (R-Envelope).
        let arg_env = op_arg_env(&info.sig.attrs, info.sig.role, kind);
        let loaned = !op_arg_env(&info.sig.attrs, info.sig.role, Kind::Tail).s;
        let edges = taken.edges();
        if may_halt(kind) {
            let halting = |why: String| {
                format!(
                    "`{cap}.{op}` is `{kind}`, so its clause may be `terminal`: it runs this callback argument under its halting frame, where no edge and no `diverge` are admitted, and {why}"
                )
            };
            // Each cause is its own failure, which narrowing may remove, but not a callback
            // parameter's.
            if let Some(g) = taken.calls.first() {
                let why = format!(
                    "it runs callback parameter `{g}`, whose divergence only its caller sees"
                );
                self.err(Rule::Conform, span, halting(why));
            }
            if let Some(x) = taken.breach(edges) {
                let notes = self.way(&x, Some(span)).into_iter().collect();
                self.err_blamed(
                    Rule::Conform,
                    span,
                    halting(x.to_string()),
                    notes,
                    vec![x.why],
                );
            }
            if taken.diverge {
                let notes = (taken.diverge_site().into_iter())
                    .map(|at| Note {
                        span: at,
                        msg: "this may diverge".into(),
                        surface: None,
                    })
                    .collect();
                let why = "the callback may diverge".to_string();
                let blame = vec![taken.diverge_why()];
                self.err_blamed(Rule::Conform, span, halting(why), notes, blame);
            }
            // What its closure arguments run as an owner's backing, which their effect charges
            // nothing for, the clause runs under the restriction too, as every restricting
            // extent holds it (R-Owner clause 7): a backing in view may diverge as a perform
            // through it may, blamed on its `terminates`; one this code was handed, out of view,
            // only where this code is bounded without `diverge`, whose callers hold it
            // (R-BoundSupply clause 4).
            for (c, p) in closures.iter().zip(&decl.params) {
                let Some(c) = c.as_ref().filter(|_| !p.held) else {
                    continue;
                };
                let mut held: Vec<Held> = (ctx.scoped_caps())
                    .filter(|(_, b)| c.eff.backs.contains(&b.uid))
                    .map(|(_, b)| {
                        Held::Cap(Handed {
                            sig: &b.sig,
                            run: Run::Uncharged,
                            charge: b.sig.atom(),
                            why: Some(b.cause(Narrowing::Attr(BoundAttr::Terminates))),
                            say: Box::new(move |_, _| {
                                halting(format!(
                                    "it runs the `{}` capability as an owner's backing, whose clauses may diverge",
                                    b.sig.key()
                                ))
                            }),
                        })
                    })
                    .collect();
                if let Some(runs) = self.unseen_run(ctx, flow, &c.eff.backs) {
                    let why = format!("it runs {runs} this code was handed, which it does not see");
                    held.push(Held::Unseen(halting(why), ChargedBy::Extent));
                }
                self.enter_extent(&Extent::terminates(span), held);
            }
        } else if loaned && !taken.susp.is_empty() {
            let recv = info.cause(Narrowing::Attr(BoundAttr::Shared));
            self.err_blamed(
                Rule::Loan,
                span,
                format!("`{cap}` is an exclusive receiver: its clause calls this callback argument while holding the receiver loan, and the callback may suspend"),
                Vec::new(),
                vec![taken.susp_why(|_| true), recv],
            );
        } else if !edges.subset(arg_env) {
            let who =
                format!("the callback passed to `{cap}.{op}`, which its `{kind}` clause runs,");
            self.breaks_envelope((&taken, edges.minus(arg_env)), &who, span);
        }
        ctx.restrict_callbacks(&taken.calls, arg_env);
        // Each argument meets its parameter's declared limit as a callee's envelope is met
        // (R-Envelope clauses 1, 12): the closure's edges the clause may let it take, a `held`
        // one's all, and a callback passed on, or one the closure calls, take it; a forwarded
        // `held` parameter too, which the forwarder's own op must then declare (clause 11).
        let all = (args.iter().zip(closures)).zip(&decl.params);
        for ((arg, c), p) in all {
            let env = self.declared_edges(&p.ty);
            if env == Edges::ALL {
                continue;
            }
            let mut calls = ctx.callback_args(std::slice::from_ref(arg));
            if let Some(c) = c.as_deref() {
                let judged = if p.held { Edges::ALL } else { arg_env };
                let who = || format!("the callback passed for `{}` of `{cap}.{op}`", p.name);
                self.supplied_within(c, (env, judged), who, span);
                calls.extend(c.eff.calls.iter().cloned());
            }
            ctx.restrict_callbacks(&calls, env);
        }
        for ((arg, c), (p, o)) in args
            .iter()
            .zip(closures)
            .zip(decl.params.iter().zip(&a.origins))
        {
            if matches!(&p.ty, Ty::Fn(f) if f.portable) {
                let arg = (c.as_deref(), arg, o);
                self.spawn_check_arg(ctx, flow, arg, arg.1.span, (&fixed(), Runs::Shared));
            }
        }
        // A clause that holds what may not move to another thread while it runs a callback
        // argument: the callback may not move the task, and a callback parameter passed on, or
        // one a passed closure calls, carries that to this code's caller (R-Migrate).
        if info.sig.pins_arg(op) {
            let why = format!(
                "the clause of `{cap}.{op}` holds state that may not move to another thread while it runs its callback argument"
            );
            let moves: Fact = (closures.iter().zip(&decl.params))
                .filter(|(_, p)| !p.held)
                .filter_map(|(c, _)| c.as_deref())
                .filter(|c| c.moves_handed())
                .flat_map(ClosureSig::moves_handed_why)
                .collect();
            if inline.migrates() || !moves.is_empty() {
                let pins = info.moves(Via::PinsArgs(op.to_string()));
                self.err_blamed(
                    Rule::Migrate,
                    span,
                    format!("{why}, and the callback argument may move the task"),
                    Vec::new(),
                    vec![inline.strict_why().into_iter().chain(moves).collect(), pins],
                );
            }
            let pin = Pin {
                why: vec![(span, why, info.moves(Via::PinsArgs(op.to_string())))],
                ..Pin::default()
            };
            ctx.pin_callbacks(&inline.calls, &pin);
        }
        // A clause that may move the task on the path of an abort out of its callback argument,
        // whose value it cannot see: what the callback's aborts carry must move with it, and a
        // callback parameter passed on, or one a passed closure calls, carries the hold to this
        // code's caller (R-Migrate clause 10).
        if info.sig.aborts_arg(op) {
            let moves = info.moves(Via::AbortsArgs(op.to_string()));
            let doing = format!(
                "the clause of `{cap}.{op}` may move the task to another thread on the path of an abort out of its callback argument"
            );
            let calls = inline.calls.iter().cloned().collect();
            let held = (Some(&inline), &calls);
            self.closure_abort_check(ctx, flow, held, &moves, (span, &doing));
        }
        // The clause may read through a `Ref` argument: `get⟨r⟩` happens here (R-RegionRef).
        for t in &a.tys {
            self.idx.ref_regions(t, &mut eff.gets);
        }
        // R-Spawn: a `cross` handler's clause may hand each `held` argument to another thread as
        // a task, with everything it captures.
        let cross_held =
            info.sig.attrs.dispatch == Dispatch::Cross && decl.params.iter().any(|p| p.held);
        if cross_held {
            let cross = info.cause(Narrowing::Attr(BoundAttr::Local));
            let all = (args.iter().zip(closures).zip(&a.origins))
                .zip(&decl.params)
                .zip(&forwards);
            for (((arg, c), o), _) in all.filter(|((_, p), f)| p.held && !**f).map(|(x, _)| x) {
                let arg = (c.as_deref(), arg, o);
                self.spawn_check_arg(ctx, flow, arg, span, (&cross, Runs::Task));
            }
        }
        let met = self.typed(ctx, flow, &a.closures, &a.tys, &a.origins);
        let what = format!("`{cap}.{op}`");
        self.point_check(ctx, flow, (&here, &met), span, &what);
        // An abort of the op learns nothing of its result (R-EnsureFact clause 3).
        if !decl.ensures.is_empty() {
            self.assume_ensured(ctx, flow, (site, &decl.ret), ensured);
        }
        if info.sig.holds_args(op) {
            let moves = info.moves(Via::HoldsArgs(op.to_string()));
            let what = format!("the clause of `{cap}.{op}`");
            let all = (0..a.origins.len()).map(|i| (i, moves.clone()));
            let task = |i: usize| cross_held && decl.params.get(i).is_some_and(|p| p.held);
            self.held_args_check(ctx, flow, all, task, &a.origins, span, &what);
        }
        self.bound_calls(ctx, flow, &here.calls, span);
        // A task is pending once the perform's point is checked; its copies, taken at its
        // literal, run beside the tasks later arguments handed over.
        for (t, at_literal) in &tasks {
            if let (Some(id), Some(from)) = (self.hold_task(ctx, flow, t), *at_literal) {
                self.beside_later_args(ctx, flow, id, from, t.span);
            }
        }
        self.take_forwards(ctx, flow, args, &forwards);
        eff.join(here);
        let ty = match kind {
            Kind::Raise | Kind::Terminal => Ty::Never,
            Kind::Tail | Kind::Fallible | Kind::Linear | Kind::Once => decl.ret.clone(),
        };
        ExprInfo::new(ty, eff).with_origins(origins)
    }

    /// R-Held clause 8: a task handed to capability `info` takes edges only to that handler,
    /// where it runs as `info`'s clauses resume it; its effect `eff` (the literal's, at
    /// `span`) takes no other, reported where it arises in the task, which handles it inside.
    /// An edge to a level only the executor has in scope is the executor's. Where other
    /// capabilities share its level (capability parameters, all outside this code), an A edge
    /// is the executor's by its causes (the ops of the instances it may abort through) and an
    /// S edge by the instances whose suspending clauses the task may run (`Eff::susp_on`):
    /// the executor's own and its Δ_inst's. A callback the task calls (`cb`, how the message
    /// names it) is held to the same where it is supplied (decision 13071).
    fn task_edges(&mut self, ctx: &Ctx, info: &CapInfo, eff: &Eff, span: Span, cb: Option<&str>) {
        let who = cb.unwrap_or("this task");
        let (not_exec, not_its) = match cb {
            Some(_) => (
                "which is not the executor of the task it runs in",
                "which is not that task's executor",
            ),
            None => (
                "which is not the executor it is handed to",
                "which is not its executor",
            ),
        };
        let (inside, rule) = match cb {
            Some(_) => ("the callback", " (R-Held clause 8)"),
            None => ("the task", ""),
        };
        let own: BTreeSet<usize> = info.entered().collect();
        let at_level = |l: Level| -> Vec<(&str, &CapInfo)> {
            (ctx.scope_caps())
                .filter(|(_, c)| c.level == l && !own.contains(&c.uid))
                .collect()
        };
        let exec = info.sig.key();
        let named = |blame: &Fact, c: &CapInfo| {
            blame
                .iter()
                .any(|b| matches!(b, Cause::Cap(u, _) if *u == c.uid))
        };
        // An S edge on another handler is refused whatever its kind; a `once` op's A edge is its
        // clause's cancellation of that suspension, refused with it.
        let mut suspended = BTreeSet::new();
        for &l in &eff.susp {
            let mut caps = at_level(l);
            if l == info.level {
                if caps.is_empty() {
                    continue;
                }
                caps.retain(|(_, c)| eff.susp_on.contains(&c.uid));
                if caps.is_empty() {
                    continue;
                }
            } else if caps.iter().any(|(_, c)| eff.susp_on.contains(&c.uid)) {
                caps.retain(|(_, c)| eff.susp_on.contains(&c.uid));
            }
            suspended.insert(l);
            let (core, surface) = Self::task_edge_names(&caps);
            let why = format!(
                "a task runs where `{exec}`'s clauses resume it, outside this code, and suspends only on that handler{rule}"
            );
            let msg = format!(
                "{who} may suspend on {core}, {not_exec}: {why}; perform on the executor, or install the handler inside {inside}"
            );
            let surf = format!(
                "{who} may suspend on {surface}, {not_its}: {why}; perform on the executor, or install the handler inside the closure"
            );
            let at = eff.level_site(l).unwrap_or(span);
            if let Some(i) = self.err_blamed(Rule::Held, at, msg, Vec::new(), Vec::new()) {
                self.diags[i].surface = Some(surf);
            }
        }
        for &l in &eff.aborts {
            let raise = eff.raises.contains(&l);
            if !raise && suspended.contains(&l) {
                continue;
            }
            let mut caps = at_level(l);
            let mut blame = eff.aborts_why(|x| x == l);
            if l == info.level {
                if caps.is_empty() {
                    continue;
                }
                blame.retain(|c| !matches!(c, Cause::Cap(u, _) if own.contains(u)));
            }
            if blame.is_empty() {
                continue;
            }
            if caps.iter().any(|(_, c)| named(&blame, c)) {
                caps.retain(|(_, c)| named(&blame, c));
            } else if caps.iter().any(|(_, c)| eff.caps.contains(&c.uid)) {
                caps.retain(|(_, c)| eff.caps.contains(&c.uid));
            }
            let (core, surface) = Self::task_edge_names(&caps);
            let why = format!(
                "a task runs where `{exec}`'s clauses resume it, outside this code, and takes edges only to that handler{rule}"
            );
            let (msg, surf) = match raise {
                true => (
                    format!(
                        "{who} may abort through {core}, {not_exec}: {why}; handle the error inside {inside} and hand the outcome back through a `Join`, or perform on the executor"
                    ),
                    format!(
                        "{who} may throw through {surface}, {not_its}: {why}; catch it inside the closure (`catch(|| …)`) and hand the outcome back through a `Join`"
                    ),
                ),
                false => (
                    format!(
                        "{who} may be cancelled through {core}, {not_exec}: {why}; perform on the executor, or install the handler inside {inside}"
                    ),
                    format!(
                        "{who} may be cancelled through {surface}, {not_its}: {why}; perform on the executor, or install the handler inside the closure"
                    ),
                ),
            };
            let at = eff.abort_site_at(l).unwrap_or(span);
            if let Some(i) = self.err_blamed(Rule::Held, at, msg, Vec::new(), vec![blame]) {
                self.diags[i].surface = Some(surf);
            }
        }
    }

    /// The names of `caps` as the core and surface diagnostics write them.
    fn task_edge_names(caps: &[(&str, &CapInfo)]) -> (String, String) {
        let names = |name: &dyn Fn(&str, &CapInfo) -> String| match caps.is_empty() {
            true => "a handler outside it".to_string(),
            false => (caps.iter().map(|(n, c)| format!("`{}`", name(n, c))))
                .collect::<Vec<_>>()
                .join(" or "),
        };
        let core = names(&|n, _| n.to_string());
        let surface = names(&|_, c| {
            SurfaceAtom(&c.sig.effect, c.sig.args.iter(), c.sig.region.as_deref()).to_string()
        });
        (core, surface)
    }

    /// R-Spawn for argument `arg`, with what it borrows `o`, handed to code that may start it
    /// on another thread, once or on several at once (`runs`): a closure by its summary `c`, a
    /// closure or callback local by name.
    fn spawn_check_arg(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (c, arg, o): (Option<&ClosureSig>, &Expr, &BTreeSet<usize>),
        span: Span,
        (cross, runs): (&Fact, Runs),
    ) {
        match c {
            Some(c) => self.spawn_check(ctx, flow, c, o, span, cross, runs),
            None => {
                if let Some(id) = ctx.var_local(arg)
                    && matches!(ctx.locals[id].ty(), Ty::Fn(..))
                {
                    self.spawn_check_local(ctx, flow, id, span, (cross, runs));
                }
            }
        }
    }

    /// R-Held clause 1's forward: which arguments of this perform are a plain `held` parameter
    /// of the clause it is written in (a `held(g)` one is only `task_in(g, f)`'s, clause 11, which
    /// `held_misuses` reports). Each is admitted only as the `held(g)` argument of a perform on
    /// a capability of the handler's Δ_inst whose group argument is `&self.g`, `g` a field of
    /// type `Group`, directly in a clause of a `cross` handler: its task is still the outer
    /// perform site's, held until this handler's `with` ends (clause 6), so no record is made
    /// here and the argument is no callback this clause runs (R-Envelope clause 4). Any other
    /// is R-Held here; either way the perform takes the parameter (`take_forwards`).
    fn held_forwards(
        &mut self,
        ctx: &Ctx,
        info: &CapInfo,
        params: &[Param],
        args: &[Expr],
    ) -> Vec<bool> {
        let Some(cl) = ctx.clause.as_ref().filter(|c| !c.finally) else {
            return vec![false; args.len()];
        };
        let held = |a: &Expr| {
            matches!(&a.kind, ExprKind::Var(x)
                if cl.held.iter().any(|(h, g)| h == x && g.is_none()))
        };
        let group_field = |p: &Param| {
            let j = params
                .iter()
                .position(|q| Some(&q.name) == p.group.as_ref())?;
            let ExprKind::Borrow(Mutability::Shared, e) = &args.get(j)?.kind else {
                return None;
            };
            let f = self_field(e)?;
            cl.fields.iter().find(|h| h.name == f && h.ty == Ty::Group)
        };
        let mut out = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            let forwarded = held(a);
            out.push(forwarded);
            if !forwarded {
                continue;
            }
            let p = params.get(i);
            let ok = ctx.resume_site
                && cl.cross
                && info.level < cl.base
                && p.is_some_and(|p| p.held && group_field(p).is_some());
            if !ok {
                self.err(
                    Rule::Held,
                    a.span,
                    "a `held` parameter is forwarded only as the `held(g)` argument of a perform on a capability of this handler's Δ_inst whose group argument is `&self.g`, `g` a `Group` field, directly in a clause of a `cross` handler: there the task is still its perform site's, held until this handler's `with` ends",
                );
            }
        }
        out
    }

    /// The `held` parameters `held_forwards` found handed on: the perform takes each, as
    /// `task(f)` does (R-Held clause 1).
    fn take_forwards(&self, ctx: &Ctx, flow: &mut Flow, args: &[Expr], forwards: &[bool]) {
        for (a, _) in args.iter().zip(forwards).filter(|(_, f)| **f) {
            if let ExprKind::Var(x) = &a.kind
                && let Some(&Binding::Local(id)) = ctx.lookup(x)
                && ctx.locals[id].held_param
            {
                flow.set(id, false);
            }
        }
    }

    /// Whether a `held` literal copies its capture of local `l` where it is written (R-Held
    /// clause 4): a `copy` local, unless it is a `fn` value whose code reads the environment its
    /// literal built in this frame, which its copy still points to and so is captured by
    /// reference.
    fn copied_capture(&self, l: &LocalInfo) -> bool {
        let reads = (l.closure.as_ref()).is_some_and(|c| c.reads_environment());
        matches!(l.kind, LocalKind::Var(_)) && !reads && self.local_is_copy(l)
    }

    /// R-Held at a perform site: a `held` argument is a task handed to the capability's
    /// executor, whose record (`Task`) this makes: it holds what the literal captures by
    /// reference, and its copy captures, read as they were at the literal (`Args::at_literal`),
    /// and the values its `move(…)` list moves in by what they borrow and the regions they
    /// name, one it may write through as a copy in its frame (`task_copy`). Under a `cross`
    /// handler the task may run on another thread, which `check_perform` checks (R-Spawn,
    /// `Runs::Task`). Returns the records, held (`hold_task`) once the perform's point is
    /// checked, each a literal's with the number of locals at the literal.
    fn held_args(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        info: &CapInfo,
        (params, forwards): (&[Param], &[bool]),
        args: &[Expr],
        got: &Args,
    ) -> Vec<(Task, Option<usize>)> {
        let held = params.iter().zip(args).zip(&got.closures).zip(&got.origins);
        let mut tasks = Vec::new();
        for (k, ((((p, a), c), o), &fwd)) in held.zip(forwards).enumerate() {
            if !p.held || fwd {
                continue;
            }
            // Only a literal is handed over: lowering copies the captures of the literal the
            // argument's value is, not of another the argument's blocks hold.
            let Some(c) = c.as_ref().filter(|_| literal_value(a)) else {
                self.err(
                    Rule::Held,
                    a.span,
                    "a `held` argument is a closure literal, or a block whose value is one: its captures are checked here, where it is handed over",
                );
                continue;
            };
            let (mut deps, mut copies, mut values) = (BTreeSet::new(), Vec::new(), Vec::new());
            for (o, ty) in &c.moved {
                self.task_copy((ctx, flow), (o, ty, None), (&mut deps, &mut copies));
                values.push(ty.clone());
            }
            // A `copy` capture is copied where the literal is written, before later arguments
            // run (`copied_capture`): what it borrows is what the local held there.
            let at_literal = got.at_literal.get(k).and_then(Option::as_ref);
            for &id in o.iter().filter(|&&id| Some(id) != info.node) {
                let l = &ctx.locals[id];
                if self.copied_capture(l) {
                    let origins = (at_literal.into_iter().flat_map(|l| &l.origins))
                        .find_map(|(x, o)| (*x == id).then_some(o))
                        .unwrap_or_else(|| flow.origins(id));
                    // By the way the local leads, if it holds still what the copy does.
                    let way = (origins == flow.origins(id))
                        .then(|| self.way_behind(ctx, flow, id))
                        .flatten();
                    let of = (origins, l.ty(), way);
                    self.task_copy((ctx, flow), of, (&mut deps, &mut copies));
                    values.push(l.ty().clone());
                } else {
                    deps.insert(id);
                }
            }
            // What each callback parameter it calls or hands on captures, which this code
            // cannot see but its caller bound (R-Held clause 5).
            let called =
                |l: &LocalInfo| (l.callback.as_ref()).is_some_and(|g| c.eff.calls.contains(g));
            for (id, _) in ctx.locals.iter().enumerate().filter(|(_, l)| called(l)) {
                deps.extend(flow.origins(id).iter().copied());
            }
            // Its code runs the owners' backings its literal does, where the executor's `with`
            // drives it: the forwarder's executors', when it is forwarded.
            let backs = match info.forwards.is_empty() {
                true => c.eff.backs.clone(),
                false => VecSet::new(),
            };
            let task = Task {
                uid: info.uid,
                deps,
                copies,
                values,
                enters: c.eff.enters.clone(),
                backs,
                body: Some(c.clone()),
                of: None,
                span: a.span,
            };
            tasks.push((task, at_literal.map(|l| l.locals)));
            // A task this instance forwards runs under its executors' delimiters: its S and A
            // edges are judged as a task of each would be, by the instances it depends on for
            // them (R-Held clauses 6, 8, 10), while what it reads is held until this `with` ends.
            for &x in info.forwards.iter() {
                let deps = edge_nodes(ctx, &c.eff, x);
                if !deps.is_empty() {
                    let span = a.span;
                    let (copies, values, enters, body) =
                        (Vec::new(), Vec::new(), VecSet::new(), None);
                    let task = Task {
                        uid: x,
                        deps,
                        copies,
                        values,
                        enters,
                        backs: c.eff.backs.clone(),
                        body,
                        of: None,
                        span,
                    };
                    tasks.push((task, None));
                }
            }
        }
        tasks
    }

    /// A value a task holds in its frame (a `copy` capture, a value its `move(…)` list moves
    /// in) that borrows `o`: the task depends on that and on the regions its type names, as a
    /// borrow does, of a copy local too (`region_nodes`), and as `region_owners` says of a
    /// region the value owns. Where it may write through the value (an `&mut`), or the value
    /// holds handles into region storage (`value_handles`), it is a copy of its frame holding
    /// them: through the first it writes (R-Held clause 5, R-Spawn clause 19), and the second is
    /// a local whose type reaches those regions, which every write of their storage writes
    /// (R-Spawn clause 12), whatever binds the region.
    fn task_copy(
        &self,
        (ctx, flow): (&Ctx, &Flow),
        (o, ty, way): (&BTreeSet<usize>, &Ty, Option<Route>),
        (deps, copies): (&mut BTreeSet<usize>, &mut Vec<TaskCopy>),
    ) {
        let mut named = Vec::new();
        ty.held_regions(&mut named);
        let owners = named.iter().flat_map(|r| {
            let held = self.region_held(ctx, flow, r).unwrap_or_default();
            match self.idx.owns_region(ty, r) {
                true => (held.iter().flat_map(|&b| flow.origins(b)))
                    .copied()
                    .collect(),
                false => held,
            }
        });
        let held = o.iter().copied().chain(owners);
        if self.has_mut_borrow(ty) || !self.value_handles(ty).is_empty() {
            copies.push((held.collect(), ty.clone(), way));
        } else {
            deps.extend(held);
        }
    }

    /// What holds region `r`'s storage here (R-Held clause 5): its binder or a borrowed owner's
    /// referent (`Ctx::region_nodes`), else the instance of a capability serving `r` (an
    /// `Alloc` or `Free` of `r`, or of `_` for the ambient region), whose storage ends with it;
    /// `Some` of none where nothing can end it first (`heap`, the root's), `None` where nothing
    /// here holds it (a region parameter, `_` no capability serves).
    fn region_held(&self, ctx: &Ctx, flow: &Flow, r: &str) -> Option<BTreeSet<usize>> {
        if r == prelude::HEAP {
            return Some(BTreeSet::new());
        }
        let nodes = ctx.region_nodes(flow, r);
        if !nodes.is_empty() {
            return Some(nodes);
        }
        let serves = |c: &CapInfo| {
            self.idx.carries_region(&c.sig.effect)
                && c.sig.region.as_deref().unwrap_or(AMBIENT) == r
        };
        let cap = ctx.scope_caps().find(|(_, c)| serves(c));
        cap.map(|(_, c)| c.node.into_iter().collect())
    }

    /// What a value of type `ty` in a task's frame holds storage in that the code holding the
    /// task cannot name to a bound (R-Held clause 10): a region nothing here holds
    /// (`region_held`; a region parameter, `_` no capability serves), or the storage behind a
    /// type parameter not bounded `copy`, which its instantiation may place in such a region.
    /// Never what a borrow reaches, which its referent holds.
    fn unheld_storage(&self, ctx: &Ctx, flow: &Flow, ty: &Ty) -> Option<Storage> {
        let mut regions = Vec::new();
        ty.frame_regions(&mut regions);
        let unbound = |r: &String| self.region_held(ctx, flow, r).is_none();
        if let Some(r) = regions.into_iter().find(unbound) {
            return Some(Storage::Region(r));
        }
        let mut behind = BTreeSet::new();
        if !matches!(ty, Ty::Borrow(..)) {
            self.storage_regions(ty, &mut behind);
        }
        behind.into_iter().find(|s| matches!(s, Storage::Param(_)))
    }

    /// R-Escape's message for `unheld_storage`'s answer `r` about a value of type `ty` in the
    /// frame of a task handed to capability `cap` (`info`): what may end first, and what to
    /// write instead where the code can write it (a scope only over a `Tasks` executor, and
    /// none in a clause, which can neither install one nor name the region to a bound).
    fn unheld_msg(
        &self,
        ctx: &Ctx,
        (cap, info): (&str, &CapInfo),
        (r, ty): (&Storage, &Ty),
    ) -> String {
        let (what, last) = match r {
            Storage::Param(t) => (
                format!(
                    "whose `{t}` may hold storage in a region this code cannot name, as its instantiation decides"
                ),
                None,
            ),
            Storage::Region(g) | Storage::Allocator(g) => (
                format!("whose storage lies in region `{g}`, which this code binds nowhere"),
                Some(format!("hand the task over where `{g}`'s owner is bound")),
            ),
        };
        let head = format!(
            "a `held` argument is a task that may run until `{}`'s `finally` ends, and it holds a `{ty}`, {what}: that storage may end first, and code beside the task may write it unseen",
            info.sig.key()
        );
        let mut ways = Vec::new();
        if (ctx.clause.as_ref()).is_some_and(|c| !c.finally) {
            ways.push("A clause can neither install a scope nor name that storage to a bound: hand the task over from the handler's `finally`, inside a scope over the executor".to_string());
        } else {
            if info.sig.key() == "Tasks" {
                ways.push(format!(
                    "Fork it into a scope this code installs over `{cap}`, whose `with` ends first (`with sc = Scope[{cap}]({cap}.open()) {{ sc.fork(…) }}`)"
                ));
            }
            ways.push(format!(
                "capture a borrow the caller lends instead (a parameter of type `&…`), which `{cap}`'s bound can name `inside(…)`"
            ));
        }
        ways.extend(last);
        if let Some(first) = ways.first_mut()
            && let Some(c) = first.get(..1)
        {
            *first = c.to_uppercase() + &first[1..];
        }
        format!("{head}. {}", ways.join("; or "))
    }

    /// R-Held clauses 6 and 10: this code holds task record `task` where it hands the task over
    /// and wherever it inherits the record from code it runs (a literal's body, at the literal;
    /// a callee, through its `inside` bounds). What depends on the code holding it is derived
    /// here, whatever the route. The task is a child (`LocalKind::Child`, R-Spawn clauses
    /// 14, 19) of the scope binding the instance it goes to: its `with`'s, where that is in
    /// this code, else this code's whole body (a capability parameter, whose `with` ends after
    /// it returns); never the scope a closure called by name binds its capability parameters
    /// in, which names the instance its call supplies and ends with the call
    /// (`run_closure_here`). In `finally`, a task entering the own capability also depends on
    /// the `self` fields its clauses read (`reentry_deps`). Where the `with` is not in this
    /// code, it may depend on nothing but the instance and what the bound has its `with` inside
    /// (else R-Escape at the hand-over). In a closure literal's body the record goes on to the
    /// enclosing code (`Ctx::held_out`). It starts where it is handed over (the perform does
    /// what its body does, R-Held clause 8), so no later point starts it (no
    /// `LocalInfo::child`), and it holds what it depends on until that scope ends; under a
    /// `cross` handler it runs on another thread (`elsewhere`). The copies in its frame it may
    /// write through are nodes of the same scope it depends on (R-Spawn clause 19). Scope ends
    /// and its `with`'s end check what it holds (R-Escape); a use meets its loans (R-Loan) and,
    /// under a `cross` handler, runs beside it (R-Spawn clauses 14 and 19). A record that holds
    /// nothing and carries no body makes no child. Returns the child it makes.
    pub(super) fn hold_task(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        task: &Task,
    ) -> Option<usize> {
        let called = |i: usize| ctx.layers.iter().any(|l| l.from + 1 == i);
        let bound = (ctx.scopes.iter().enumerate().rev())
            .filter(|&(i, _)| !called(i))
            .find_map(|(i, s)| {
                s.iter().find_map(|(n, b)| match b {
                    Binding::Cap(c) if c.uid == task.uid => Some((i, n.as_str(), &**c)),
                    _ => None,
                })
            });
        let (s, cap, info) = bound?;
        // In `finally`, running it may read `self` through the own capability.
        let mut deps = &task.deps | &ctx.reentry_deps(&task.enters);
        if !ctx.withs.contains(&info.level) {
            // Its own instance outlives it, and what its bound has its `with` inside.
            let all = (task.copies.iter().flat_map(|(o, ..)| o))
                .chain(&deps)
                .copied()
                .collect();
            // A loan is no storage (`loan_marker`): what it borrows is reached beside it.
            let late = flow.reach(&all).into_iter().find(|&id| {
                Some(id) != info.node && !info.inside.contains(&id) && !ctx.loan_marker(id)
            });
            if let Some(id) = late {
                // Where the node is a parameter's, the bound may say the `with` is inside it
                // (R-Bound); a local of this code ends when it returns, so only binding it
                // elsewhere or moving it into the task helps.
                let (why, ends) = match ctx.nodes.inside_names.get(&id) {
                    Some(x) => (
                        Fact::from([Cause::Cap(info.uid, Narrowing::Inside(x.clone()))]),
                        "which may end first".to_string(),
                    ),
                    None => (
                        fixed(),
                        "which this code binds, so it ends when this code returns, possibly first: bind it outside this code (where a callback's bound says `inside(captures)`, what the literal captures outlives the `with`) or `move` it into the task".to_string(),
                    ),
                };
                let l = &ctx.locals[id];
                let what = match matches!(l.kind, LocalKind::Referent)
                    && ctx.callbacks.contains_key(&l.name)
                {
                    true => format!(
                        "it calls callback `{0}`, whose captures its caller bound and which may end first: install the executor inside what `{0}` captures (`inside({0})` on its bound), or write the code the task runs in its literal",
                        l.name
                    ),
                    false => format!("it captures `{}`, {ends}", l.label()),
                };
                let msg = format!(
                    "a `held` argument is a task that may run until `{}`'s `finally` ends, and {what}",
                    info.sig.key(),
                );
                self.err_blamed(Rule::Escape, task.span, msg, Vec::new(), vec![why]);
                return None;
            }
            // A value in its frame reaches storage that only a binder of its region can hold
            // here; one in a region this code binds nowhere (a region parameter, `_`), or behind
            // a type parameter its instantiation may place in one, no bound can have the `with`
            // inside, and the code supplying it cannot see the task. A literal's body hands the
            // record on to the code it is written in, which judges it.
            let judged_out = s == 0 && ctx.held_out.is_some();
            let unheld = (task.values.iter())
                .filter(|_| !judged_out)
                .find_map(|ty| self.unheld_storage(ctx, flow, ty).map(|r| (r, ty)));
            if let Some((r, ty)) = unheld {
                let msg = self.unheld_msg(ctx, (cap, info), (&r, ty));
                self.err_blamed(Rule::Escape, task.span, msg, Vec::new(), vec![fixed()]);
                return None;
            }
        }
        let (level, cross) = (info.level, info.sig.attrs.dispatch == Dispatch::Cross);
        if let (0, Some(out)) = (s, &mut ctx.held_out) {
            task.leave(out);
        }
        let holds = |o: &BTreeSet<usize>| !o.is_empty();
        if !holds(&deps) && task.copies.is_empty() && task.body.is_none() && task.of.is_none() {
            return None;
        }
        let span = task.span;
        for (held, ty, way) in &task.copies {
            let id = ctx.locals.len();
            ctx.locals.push(LocalInfo::new(
                "task copy",
                LocalKind::Var(None),
                ty.clone(),
                level,
                span,
            ));
            flow.set(id, true);
            flow.set_origins(&ctx.locals, id, held.clone());
            if let Some(way) = way {
                flow.routes.insert(id, way.clone());
            }
            ctx.scopes[s].push(("<task copy>".into(), Binding::Local(id)));
            deps.insert(id);
        }
        let id = ctx.locals.len();
        // Named by the first captured local whose value reaches what the task depends on, so a
        // message about the task names the capture (`<held task capturing chunk>`).
        let capture = (task.body.iter()).flat_map(|b| &b.captured).find(|(n, _)| {
            matches!(ctx.lookup(n), Some(&Binding::Local(x))
                if deps.contains(&x) || flow.origins(x).iter().any(|o| deps.contains(o)))
        });
        let name = match capture {
            Some((n, _)) => format!("held task capturing {n}"),
            None => "held task".to_string(),
        };
        let mut child = LocalInfo::new(name, LocalKind::Child, Ty::Unit, level, span);
        child.elsewhere = cross;
        child.closure = task.body.clone();
        child.task_backs = task.backs.clone();
        child.callback = task.of.clone();
        ctx.locals.push(child);
        ctx.has_children = true;
        flow.set(id, true);
        flow.record_stores(id, &deps, span, true);
        flow.set_origins(&ctx.locals, id, deps);
        ctx.scopes[s].push(("<held task>".into(), Binding::Local(id)));
        Some(id)
    }

    /// Whether the `with` of `got[i]`, supplied for `caps[i]` at a call of a callback or box, is
    /// inside what `x` names among them.
    pub(super) fn is_inside(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (caps, got): (&[CapParam], &[CapInfo]),
        i: usize,
        x: &Inside,
    ) -> bool {
        Supplied {
            token_moves: &|ctx: &Ctx, flow: &Flow, c: &CapInfo| {
                self.token_moves(ctx, flow, c, &fixed())
            },
            ctx,
            flow,
            unit: (caps, got, (&[], &[])),
            captures: &BTreeSet::new(),
            i,
        }
        .outside(x)
        .is_none()
    }

    /// A callee's tasks at a call (R-Held clause 10): a bound `inside(x)` on its capability
    /// parameter `i` says a task through it may depend on what `x` names until that `with`'s
    /// `finally` (R-Bound's lifetime row; a private function infers it from such a task). Where
    /// the call meets the component (`Supplied::outside`; where it does not, R-Bound has
    /// reported the call), this code holds such a task through the capability supplied for
    /// `i` (`hold_task`): for a borrow parameter `l`, a copy of the argument for it (of type
    /// `tys[l]`), and for a capability parameter, an entry of the instance supplied for it. A
    /// task holding argument `l` whose backings the callee enters (`enters`, its summary's
    /// `enters_backings`) may run them where its `with` drives it. Those that enter a capability
    /// serving no region are the ones held where `late`.
    fn hold_inside_args(
        &mut self,
        (ctx, flow): (&mut Ctx, &mut Flow),
        (caps, got, bounds): (&[CapParam], &[CapInfo], &[CapBound]),
        ((params, args), tys): (ValueArgs, &[Ty]),
        (enters, late): (&BTreeSet<usize>, bool),
        span: Span,
    ) {
        for (i, (c, b)) in got.iter().zip(bounds).enumerate() {
            for x in b.inside() {
                let Inside::Name(n) = x else { continue };
                // A capability serving a region holds the region's storage for the callee's tasks
                // (`region_held`).
                let entered = caps.iter().position(|p| p.name == *n);
                let clauses = (entered.and_then(|j| got.get(j)))
                    .is_some_and(|d| !self.idx.carries_region(&d.sig.effect));
                if clauses != late {
                    continue;
                }
                let met = Supplied {
                    token_moves: &|ctx: &Ctx, flow: &Flow, c: &CapInfo| {
                        self.token_moves(ctx, flow, c, &fixed())
                    },
                    ctx,
                    flow,
                    unit: (caps, got, (params, args)),
                    captures: &BTreeSet::new(),
                    i,
                }
                .outside(x)
                .is_none();
                if !met {
                    continue;
                }
                let task = |deps, copies, enters| Task {
                    uid: c.uid,
                    deps,
                    copies,
                    values: Vec::new(),
                    enters,
                    backs: VecSet::new(),
                    body: None,
                    of: None,
                    span,
                };
                let task = match entered {
                    Some(j) => match got.get(j) {
                        // A forwarding instance's tasks run under its executors: one the callee
                        // hands it may perform on `n`'s instance, judged as theirs would be (R-Held
                        // clause 8).
                        Some(d) => {
                            for (x, deps) in forwarded_edges(ctx, c, d) {
                                let held = Task {
                                    uid: x,
                                    ..task(deps, Vec::new(), VecSet::new())
                                };
                                self.hold_task(ctx, flow, &held);
                            }
                            // The task runs its clauses beside this code: the record holds the
                            // instance, and so what its state reaches.
                            let deps = d.node.into_iter().collect();
                            task(deps, Vec::new(), VecSet::from([d.uid]))
                        }
                        None => continue,
                    },
                    None => {
                        let Some(j) = params.iter().position(|p| p.name == *n) else {
                            continue;
                        };
                        let (Some(o), Some(t)) = (args.get(j), tys.get(j)) else {
                            continue;
                        };
                        let mut backs = VecSet::new();
                        if enters.contains(&j) {
                            let carried = self.carried(ctx, flow, o);
                            backs.extend(carried.known.iter().flat_map(|b| b.entered()));
                            if carried.unseen.is_some() {
                                backs.insert(self.stand_in(ctx, flow.reach(o), false));
                            }
                        }
                        let task = match self.has_mut_borrow(t) {
                            true => task(
                                BTreeSet::new(),
                                vec![(o.clone(), t.clone(), None)],
                                VecSet::new(),
                            ),
                            false => task(o.clone(), Vec::new(), VecSet::new()),
                        };
                        Task { backs, ..task }
                    }
                };
                self.hold_task(ctx, flow, &task);
            }
        }
    }

    /// Callback parameters called here take the edges R-Edge admits here (R-Envelope), and what
    /// this frame holds here (`hold_calls`).
    fn bound_calls(&mut self, ctx: &mut Ctx, flow: &mut Flow, calls: &VecSet<String>, span: Span) {
        if calls.is_empty() {
            return;
        }
        let aborts = (calls.iter()).any(|g| ctx.callbacks.get(g).is_none_or(|e| e.a));
        let who = TrialAbort::Calls(calls.clone());
        let admitted = self.callback_edges(ctx, flow, (aborts, who), span);
        ctx.restrict_callbacks(calls, admitted);
        self.hold_calls(ctx, flow, calls, span);
    }

    /// Where callback parameters `calls` run, what the frames there hold moves with the task if
    /// one of them moves it (R-Migrate): their pins record it (`start_hold`), for the caller to
    /// check against the closures it supplies, and so do the tokens later code uses that the
    /// frame does not hold here (`leave_behind`).
    pub(super) fn hold_calls(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        calls: &VecSet<String>,
        span: Span,
    ) {
        let mut pin = Pin::default();
        let mut cbs = BTreeSet::new();
        let doing = "a callback runs here and may move the task to another thread";
        let how = (doing, "the suspension state", None);
        let hold = (&mut pin.nodes, Some(&mut cbs));
        let (mut fails, held) = self.start_hold(ctx, flow, how, hold);
        // A callback may move every frame up to the caller's: no token stays behind.
        for m in self.capturing_ops_failures(ctx, flow, &held, (doing, None)) {
            fails.push((m, Vec::new(), fixed()));
        }
        self.leave_behind(ctx, flow, (span, doing), &held, calls, &fixed());
        pin.nodes.extend(cbs);
        pin.why = (fails.into_iter())
            .map(|(m, _, why)| (span, m, why))
            .collect();
        ctx.pin_callbacks(calls, &pin);
    }

    /// What a call of a callback parameter hands it, the closure the caller supplies may hold
    /// across its own migration points (its held parameters, R-Migrate clause 6), which only
    /// that caller knows: so the callbacks that run here are pinned with what each argument
    /// (`origins`) reaches, as with what this frame holds across the call (`bound_calls`). A
    /// parameter's referent among it is the caller's to check (`CallbackSummary::holds`); other
    /// storage that may not move pins the callback itself.
    fn pin_handed(
        &self,
        ctx: &mut Ctx,
        flow: &Flow,
        calls: &VecSet<String>,
        (origins, tys): (&[BTreeSet<usize>], &[Ty]),
        span: Span,
    ) {
        let mut pin = Pin::default();
        // A value of a type parameter's may borrow what this code does not see.
        for t in tys {
            pin.handed_of.extend(self.unportable_params(t));
        }
        for (i, o) in origins.iter().enumerate() {
            let lent = tys.get(i).and_then(|t| ctx.handed_place(flow, t, o));
            self.hand_over(ctx, flow, o, lent.as_ref(), &mut pin);
            pin.nodes.extend(flow.reach(o));
            if let Some(d) = self.non_portable_dep(ctx, flow, o) {
                let msg = format!(
                    "a callback runs here and may move the task to another thread while it holds argument {}, which borrows {}",
                    i + 1,
                    ctx.non_portable_storage(d)
                );
                pin.why.push((span, msg, self.portable_cause(ctx, d)));
            }
        }
        ctx.pin_callbacks(calls, &pin);
    }

    /// The holders a store through an `&Mutex` value holding `origins` lands in (R-Store
    /// clause 2): every holder node they reach, which a `mutex(…)` of this code made, and the
    /// storage they reach that holds a mutex in place (`Positions::holds_lock`), one no `mutex(…)` here
    /// made (a parameter's referent, a local a callee's result initialised, handler state).
    /// A loan, an instance, a shape, a generation and a task hold none.
    pub(super) fn lock_holders(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        origins: &BTreeSet<usize>,
    ) -> BTreeSet<usize> {
        (flow.reach(origins).into_iter())
            .filter(|&x| {
                let l = &ctx.locals[x];
                match l.kind {
                    LocalKind::Holder
                    | LocalKind::SelfState
                    | LocalKind::State
                    | LocalKind::Frame => true,
                    LocalKind::Var(_)
                    | LocalKind::SelfField { .. }
                    | LocalKind::Element
                    | LocalKind::Pending => self.holder_positions(l.ty()).holds_lock(),
                    LocalKind::Referent => match l.ty() {
                        Ty::Borrow(_, t, _) => self.holder_positions(t).holds_lock(),
                        _ => true,
                    },
                    LocalKind::Instance
                    | LocalKind::Generation
                    | LocalKind::Variant
                    | LocalKind::Replaced
                    | LocalKind::Shared
                    | LocalKind::Child
                    | LocalKind::Home
                    | LocalKind::Lent
                    | LocalKind::Loan => false,
                }
            })
            .collect()
    }

    /// `l.with_lock(&m, f)` on a `Lock` capability: `m: &Mutex[T]` and `f: fn(&mut T) -> U`
    /// whose envelope is at most `{A}` (R-LockEnvelope, systems.md §5.3).
    #[allow(clippy::too_many_arguments)]
    fn check_with_lock(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        info: &CapInfo,
        cap: &str,
        op: &str,
        args: &[Expr],
        span: Span,
    ) -> ExprInfo {
        if op != WITH_LOCK_OP {
            self.err(
                Rule::Name,
                span,
                format!("effect `{}` has no op `{op}`", info.sig.key()),
            );
            return ExprInfo::of(Ty::Error);
        }
        if args.len() != 2 {
            self.err(
                Rule::Arity,
                span,
                format!("`{op}` takes 2 arguments, {} given", args.len()),
            );
            return ExprInfo::of(Ty::Error);
        }
        // The callback's parameter type is the cell's: both are typed once evaluated.
        let held = info.node.as_slice();
        let what = format!("`{op}`");
        // What its callback writes through the payload is said where it runs, below.
        let unknown = [Ty::Error, Ty::Error];
        let foots = [Footprint::NONE, &Footprint::All];
        let footed = (&unknown[..], &foots[..], &[][..]);
        let mut a = self.check_args_footed(
            ctx,
            flow,
            footed,
            (ArgTypes::Unknown, Seed::NONE),
            args,
            span,
            &what,
            held,
        );
        self.forget_ran(ctx, flow, held);
        // The callback runs here on the payload, storage of the mutex the `&Mutex` argument
        // points to: a closure literal's body runs on it under the lock, after the op's own
        // checks, so what it stores through its `&mut` parameter lands there (R-Escape clause
        // 15). A callback parameter's body is unknown here.
        let holders = self.lock_holders(ctx, flow, &a.origins[0]);
        let payload = [holders.clone()];
        let site = a.closures[1].as_ref().map(|c| Rc::clone(&c.site));
        if a.closures[1].is_none() {
            self.cross_args(ctx, flow, &a, &[], span);
        }
        let elem = match &a.tys[0] {
            Ty::Borrow(_, inner, _) if let Ty::Mutex(t) = &**inner => (**t).clone(),
            ty => {
                if !has_error(ty) {
                    self.err(
                        Rule::Type,
                        args[0].span,
                        format!("`{op}` takes `&Mutex[T]`, found `{ty}`"),
                    );
                }
                Ty::Error
            }
        };
        // A body not seen here may write what the payload's `&mut`s point to (R-OverflowFact
        // clause 9); a closure literal's forgets what it writes where it runs.
        if a.closures[1].is_none() && self.has_mut_borrow(&elem) {
            self.forget_reached(ctx, flow, &Led::only(ctx.past_lock(flow, &holders)));
            let cause =
                format!("{what}'s callback, which may write through what the payload holds");
            let none = BTreeSet::new();
            self.lock_ends_loans(ctx, flow, (&a.origins[0], &holders), &none, (cause, span));
        }
        // A payload holding its home's owner lives in the mutex's own region (`home` in its
        // type): the callback binds it, `for<r: region> fn(&mut T[r]) -> U`, and `U` cannot
        // name it, so nothing in that region is reached outside the lock (R-Home clause 15).
        let homed = matches!(&elem, Ty::Named(_, Some(h), _) if h == HOME)
            && self.idx.home_owner(&elem).is_some();
        let ret_ty = match &a.tys[1] {
            Ty::Fn(f)
                if homed && f.rparams.len() == 1 && f.caps.is_empty() && f.params.len() == 1 =>
            {
                let r = &f.rparams[0];
                let want_p =
                    Ty::Borrow(Mutability::Mut, Box::new(elem.subst_region(HOME, r)), None);
                self.expect_at(Position::FnParam, &want_p, &f.params[0], args[1].span);
                let mut rs = Vec::new();
                f.ret.regions(&mut rs);
                if rs.contains(r) {
                    let msg = format!(
                        "`{op}` callback returns `{}`, which names the payload's region: only the callback reaches it, under the lock",
                        f.ret
                    );
                    self.err(Rule::Escape, args[1].span, msg);
                }
                f.ret.clone()
            }
            Ty::Fn(f)
                if !homed && f.rparams.is_empty() && f.caps.is_empty() && f.params.len() == 1 =>
            {
                // A parameter borrowing an owner binds the region of the payload it is handed
                // (R-Owner), as a call's does: both are branded with it.
                let r = self.fresh_region_id("lock");
                let want_p = Ty::Borrow(Mutability::Mut, Box::new(elem), None).branded(r.name());
                let got_p = f.params[0].branded(r.name());
                self.expect_at(Position::FnParam, &want_p, &got_p, args[1].span);
                f.ret.clone()
            }
            ty => {
                if !has_error(ty) {
                    let want = if homed {
                        let p = elem.subst_region(HOME, "r");
                        format!("for<r: region> fn(&mut {p}) -> U")
                    } else {
                        format!("fn(&mut {elem}) -> U")
                    };
                    let msg = format!("`{op}` expects `{want}`, found `{ty}`");
                    self.err(Rule::Type, args[1].span, msg);
                }
                Ty::Error
            }
        };
        let closure = a.closures[1].clone();
        // The lock takes the cell back when the callback returns: nothing it returns may borrow.
        let borrows_out = closure.as_ref().is_some_and(|c| c.borrows_out);
        if (closure.is_none() || borrows_out) && self.idx.carries_borrow(&ret_ty) {
            self.err(
                Rule::ClosureBorrow,
                args[1].span,
                format!("`{op}` callback cannot return `{ret_ty}`, which can hold a borrow"),
            );
        }
        let mut eff = std::mem::take(&mut a.eff);
        self.perform_use(ctx, flow, info, cap, span);
        let mut taken = Eff::default();
        taken
            .calls
            .extend(ctx.callback_args(std::slice::from_ref(&args[1])));
        self.reentry_arg(
            ctx,
            &mut eff,
            (closure.as_deref(), &args[1]),
            (info, true),
            (&format!("an argument of `{cap}.{op}`"), span),
        );
        let mut moved = BTreeSet::new();
        if let Some(c) = &closure {
            taken.join_inside(c.eff.clone());
        }
        let mut here = self.op_eff(ctx, info, op);
        self.record_inside(&taken, span);
        here.join_here(taken.clone());
        // The lock calls the callback on the payload (R-Envelope clause 8), the call a call by
        // name makes (`fn_value_call`), its value argument the `&Mutex`: an envelope its type
        // writes is entered, handed what the payload carries, and a body this code does not see
        // enters the backings the payload brought here (R-Owner clause 9, R-BoundSupply clauses
        // 1, 2). A closure literal's body runs below, its
        // parameter depending on what the payload carries (`RunParams::Lent`).
        let callee = match &args[1].kind {
            ExprKind::Var(x) => x.as_str(),
            _ => "callback",
        };
        let (env, cb_caps) = match &a.tys[1] {
            Ty::Fn(f) => (f.limit.as_ref(), &f.caps[..]),
            _ => (None, &[][..]),
        };
        let call = (callee, env, (cb_caps, &[][..]));
        if closure.is_none() {
            let at = (span, what.as_str());
            here.join(self.fn_value_call(ctx, flow, call, Body::Unseen, (&[0], a.parts()), at));
            if let Ty::Borrow(_, m, _) = &a.tys[0]
                && let Ty::Mutex(t) = &**m
            {
                self.payload_store(ctx, flow, (t, &holders), span);
            }
        } else if let Some(e) = closure.as_ref().and_then(|c| c.ended.as_ref()) {
            // A literal's body reruns below on stand-ins of the payload, not the caller's own
            // storage: what its exit left in them (`leave_unit`) is reported here, where it is
            // handed, as for any closure handed on.
            self.report_ended(e);
        }
        // R-LockEnvelope: the critical section may not suspend (envelope is at most `{A}`).
        if !taken.susp.is_empty() {
            let who = format!("the callback of `{cap}.{op}`, which runs under the lock,");
            self.breaks_envelope((&taken, ONLY_S), &who, span);
        } else if taken.sched || taken.migrates() {
            // Inside the callback too: a suspension it handles itself is a scheduling point,
            // where another task may run and lock the mutex again, and a migration moves the
            // frames holding the lock to another thread (R-Envelope clause 8).
            let mut why = taken.sched_why();
            why.extend(taken.strict_why());
            self.err_blamed(
                Rule::Envelope,
                span,
                format!(
                    "`{cap}.{op}` holds the lock across its callback, which may reach a scheduling point or migrate the task, even through a handler it installs (R-LockEnvelope)"
                ),
                Vec::new(),
                vec![why],
            );
        }
        ctx.restrict_callbacks(&taken.calls, ONLY_A);
        // A callback parameter run here runs under the lock: its record says so, for each call
        // to meet with the closure it supplies (R-Envelope clause 8).
        let locked = Pin {
            locked: true,
            ..Pin::default()
        };
        ctx.pin_callbacks(&taken.calls, &locked);
        for t in &a.tys {
            self.idx.ref_regions(t, &mut eff.gets);
        }
        let u = Use {
            entry: Some(&here),
            handed: &a.origins,
            met: Met::Typed(&a.closures, &a.tys, None),
        };
        let loans = self.run_point(ctx, flow, (&here, u), span, &format!("`{cap}.{op}`"));
        here.loans.join(loans);
        if let (Some(site), Some(c)) = (&site, &closure) {
            // Where the payload lies: past a handle, a store into it is a store into region
            // storage (R-Store clause 3, R-RegionRef clause 3), as an assignment through the
            // handle is (decision 12634). Written `&p`, the payload lies where an assignment to
            // `p` would land (`store_cell`): an `Rc` cell, which takes no borrow, or a region's
            // storage. Else it lies past a handle in storage the argument reaches (`mx = &*h.r`
            // names `h`) whose payload holds a `Mutex` of the argument's type, or may. Each such landing is judged: the `&Mutex` may be the mutex in
            // any of them, which no field order decides.
            let binder = |r: &str| ctx.region_binder(r).ok_or_else(|| r.to_string());
            let cell = match &a.tys[0] {
                Ty::Borrow(_, m, _) => (**m).clone(),
                t => t.clone(),
            };
            let written = match &args[0].kind {
                ExprKind::Borrow(_, p) => self.store_cell(ctx, p),
                _ => None,
            };
            let mut landings: Vec<Landing> = match written {
                Some(Landing::Region(b, None)) => vec![Landing::Region(b, Some(cell.clone()))],
                Some(l) => vec![l],
                None => {
                    let storage = (flow.reach(&a.origins[0]).into_iter()).filter(|&x| {
                        matches!(
                            ctx.locals[x].kind,
                            LocalKind::Var(_)
                                | LocalKind::SelfField { .. }
                                | LocalKind::Referent
                                | LocalKind::Pending
                        )
                    });
                    let mut found: Vec<Landing> = Vec::new();
                    for x in storage {
                        let l = &ctx.locals[x];
                        // A by-value parameter's referent stands for what its borrows point to.
                        let by_value =
                            l.kind == LocalKind::Referent && !matches!(l.ty(), Ty::Borrow(..));
                        let positions = self.holder_positions(super::init::storage_ty(l));
                        let cells = (positions.list.iter())
                            .filter(|p| !p.lent || by_value)
                            .filter(|p| match p.kind {
                                PosKind::Lock => {
                                    let mutex = Ty::Mutex(Box::new(p.ty.clone()));
                                    self.carries_borrow(&p.ty)
                                        && self.idx.may_write_into(&a.tys[0], &mutex)
                                }
                                // A type parameter's value may hold one it does not show.
                                PosKind::Cell => self.holder_positions(&p.ty).opaque,
                                PosKind::Mut => false,
                            })
                            .filter_map(|p| p.handle.clone());
                        found.extend(cells.map(|c| match c {
                            Ty::RRef(r, i) | Ty::Gen(r, i) => Landing::Region(binder(&r), Some(*i)),
                            _ => Landing::Rc,
                        }));
                    }
                    found
                }
            };
            if !self.carries_borrow(&cell) {
                landings.retain(|l| !matches!(l, Landing::Rc));
            }
            let same = |r: &str| r.to_string();
            let args = (
                RunParams::Lent((&a.origins[0], &payload[0]), &landings),
                (&same as &dyn Fn(&str) -> String, span),
            );
            let (ran, held) = self.run_closure_here(ctx, flow, site, &[], args);
            // A value the callback moves out of the payload holds what the mutex did.
            if self.idx.carries_borrow(&ret_ty) {
                moved = held;
            }
            let body = Body::Ran {
                run: &ran,
                made: &c.eff,
            };
            let at = (span, what.as_str());
            self.fn_value_call(ctx, flow, call, body, (&[0], a.parts()), at);
            eff.join(ran);
        }
        self.bound_calls(ctx, flow, &here.calls, span);
        eff.join(here);
        ExprInfo::new(ret_ty, eff).with_origins(moved)
    }

    /// Whether declaring `c`'s handler `shared` would make its token portable
    /// (`CapSig::shared_would_port`) and leave its clauses legal: one holding an `&mut` writes
    /// through it, which a `shared` receiver's may not (W-Type clause 15).
    fn shared_would_port(&self, c: &CapInfo) -> bool {
        let lends = |h: &str| {
            (self.idx.handler(h))
                .is_some_and(|h| h.fields.iter().any(|f| self.exclusive_mut(&f.ty)))
        };
        c.sig.shared_would_port() && !c.handler.as_deref().is_some_and(lends)
    }

    /// R-Bound's fix for capability `c`, supplied where `need` (`shared` or `portable`) is
    /// declared: a capability parameter of the supplying code (`ctx`'s) takes it in its row;
    /// a handler that `shared` would make portable is named; else why its token may not move,
    /// naming a token it is given that may not (R-ShareCap clause 1), never `shared` for a
    /// handler with no fields or one whose cause `shared` leaves.
    fn share_fix(&self, ctx: Option<&Ctx>, c: &CapInfo, need: BoundAttr) -> Option<String> {
        let kw = if need == BoundAttr::Shared {
            "shared"
        } else {
            "portable"
        };
        if ctx.is_some_and(|ctx| ctx.cap_index.contains_key(&c.uid)) {
            return Some(format!(
                "write `{kw}` in the row of the capability parameter it is passed in"
            ));
        }
        if self.shared_would_port(c) {
            return Some(match c.handler.as_deref() {
                Some(h) => format!("declare `{h}` `shared`"),
                None => "declare the handler that serves it `shared`".to_string(),
            });
        }
        if let Some(h) = c.handler.as_deref().filter(|_| c.sig.shared_would_port()) {
            return Some(format!(
                "`{h}` writes through an `&mut` it holds, which no `shared` handler may: one that lends a `&Mutex` can be"
            ));
        }
        if !c.sig.portable_token() || c.sig.writes_behind {
            let why = match ctx {
                Some(ctx) => ctx.token_why(c),
                None => c.sig.unportable_why(None),
            };
            return Some(format!("its token may not change threads ({why})"));
        }
        (!c.sig.inst_shared)
            .then(|| "a token its handler is given is not `shared` and portable".to_string())
    }
}

/// The path of `fields`, then of an unknown step where the place lies somewhere below them
/// (`Lent::cut`): a write below it meets whatever is there.
fn below(fields: &[String], cut: bool) -> Vec<Step> {
    let any = cut.then_some(Step::Any);
    fields.iter().map(Step::field).chain(any).collect()
}

/// How a closure body run at its call binds its parameters (`Checker::run_closure_here`).
#[derive(Clone, Copy)]
pub(super) enum RunParams<'a> {
    /// To the arguments: the storage each borrows, and its type.
    Args(&'a [BTreeSet<usize>], &'a [Ty]),
    /// To storage the code running it lends and takes back (`with_lock`'s payload): borrows
    /// of it are the body's own parameters', and what it stores there that storage holds, a
    /// store into region storage, or into an `Rc` cell, where the storage lies past a handle:
    /// one store for each place the payload may lie (`Landing`). What the borrow of the mutex
    /// holds, and the storage lent.
    Lent((&'a BTreeSet<usize>, &'a BTreeSet<usize>), &'a [Landing]),
}

/// A closure body's run at a call: its parameters, and the call's instantiation of its region
/// binders and span.
type RunAt<'a> = (RunParams<'a>, (&'a dyn Fn(&str) -> String, Span));

/// A call's value parameters, each with what its argument's origins are, which an `inside`
/// component naming a borrow parameter reads (`Supplied::outside`).
pub(super) type ValueArgs<'a> = (&'a [Param], &'a [BTreeSet<usize>]);

/// `Checker::token_moves` of a capability where it is supplied.
type TokenMoves<'c> = dyn Fn(&Ctx, &Flow, &CapInfo) -> Option<(String, Fact)> + 'c;

/// Where capability parameter `i` of a unit is supplied: the calling code and the unit's
/// capabilities `got`, value arguments and, at a call of a closure or callback local, what
/// that local's origins are (its literal's captures), which the bound's `portable` and
/// `inside` components are compared against (R-Bound's table).
struct Supplied<'c> {
    /// Why capability `c`, a token, may not leave the thread here (`Checker::token_moves`).
    token_moves: &'c TokenMoves<'c>,
    ctx: &'c Ctx,
    flow: &'c Flow,
    unit: (&'c [CapParam], &'c [CapInfo], ValueArgs<'c>),
    captures: &'c BTreeSet<usize>,
    i: usize,
}

impl Supply for Supplied<'_> {
    fn lent(&self) -> Option<(String, Fact)> {
        let c = &self.unit.1[self.i];
        let (why, f) = (self.token_moves)(self.ctx, self.flow, c)?;
        Some((format!("it is a token {why}"), f))
    }
    /// `got[i]`'s `with` is nested in `x`'s lifetime where: `x` is a capability whose `with`
    /// encloses it in this unit, or that outlives the unit (supplied to it), or the same one;
    /// `x` is a borrow argument whose storage this unit bound outside that `with`; `x =
    /// captures`, at a call of a callback, its `with` is in this unit, which ends before the
    /// callback's literal's captures do, and what the callee local's literal captures this
    /// unit bound outside that `with` (a literal written inside it captures what ends first);
    /// or, `got[i]` being a capability parameter here, its own bound has it inside what `x` is
    /// (`CapInfo::inside`), else the fact that it does not, blamed on that bound where `x` is
    /// a parameter's.
    fn outside(&self, x: &Inside) -> Option<(String, Fact)> {
        let (ctx, flow) = (self.ctx, self.flow);
        let (caps, got, (vparams, args)) = self.unit;
        let c = &got[self.i];
        let in_unit = |d: &CapInfo| ctx.withs.contains(&d.level);
        // The fact that `c`'s bound does not have it inside node `n`.
        let why = |n: usize| match ctx.nodes.inside_names.get(&n).filter(|_| !in_unit(c)) {
            Some(x) => Fact::from([Cause::Cap(c.uid, Narrowing::Inside(x.clone()))]),
            None => fixed(),
        };
        // The first storage node `o` reaches that this unit did not bind outside `c`'s `with`,
        // nor `c`'s bound has it inside. A loan or variant node is no storage of its own: the
        // storage it stands for is reached beside it.
        let inner = |o: &BTreeSet<usize>| {
            let outside = |e: &usize| {
                matches!(ctx.locals[*e].kind, LocalKind::Loan | LocalKind::Variant)
                    || (in_unit(c) && ctx.locals[*e].level <= c.level)
                    || c.inside.contains(e)
            };
            flow.reach(o).into_iter().find(|e| !outside(e))
        };
        match x {
            Inside::Captures if in_unit(c) => inner(self.captures).map(|e| {
                let msg = format!(
                    "the literal captures `{}`, which is not bound outside its `with`",
                    ctx.locals[e].label()
                );
                (msg, fixed())
            }),
            Inside::Captures => Some((
                "its `with` is not in this code, so it may outlive what the literal captures"
                    .to_string(),
                fixed(),
            )),
            Inside::Name(n) => match caps.iter().position(|p| p.name == *n) {
                Some(j) => {
                    // A capability that did not resolve has its own diagnostic.
                    let d = got.get(j)?;
                    // One that is no `with` here (an owner's region capability) lives as long as
                    // what it depends on, which this unit must have bound outside `c`'s `with`.
                    let bound_outside =
                        || d.node.is_none_or(|o| inner(&BTreeSet::from([o])).is_none());
                    let nested = c.uid == d.uid
                        || (in_unit(c) && (!in_unit(d) || d.level < c.level) && bound_outside())
                        || d.node.is_some_and(|o| c.inside.contains(&o));
                    (!nested).then(|| {
                        let msg = format!(
                            "its `with` is not inside that of the `{}` supplied for `{n}`",
                            d.sig.key()
                        );
                        (msg, d.node.map_or_else(fixed, why))
                    })
                }
                None => {
                    let j = vparams.iter().position(|p| p.name == *n);
                    let e = j.and_then(|j| args.get(j)).and_then(inner)?;
                    let (who, does) = match j.map(|j| &vparams[j].ty) {
                        Some(Ty::Fn(_)) => ("the callback passed for", "captures"),
                        _ => ("argument", "borrows"),
                    };
                    let msg = format!(
                        "{who} `{n}` {does} `{}`, which is not bound outside its `with`",
                        ctx.locals[e].label()
                    );
                    Some((msg, why(e)))
                }
            },
        }
    }
}

impl Ctx {
    /// Whether node `x` is what an argument points at (`pointed`): its own storage, a shape that
    /// storage lies in, or a loan of it.
    pub(super) fn points_at(
        &self,
        (own, shapes): (&BTreeSet<usize>, &BTreeSet<usize>),
        x: usize,
    ) -> bool {
        own.contains(&x)
            || shapes.contains(&x)
            || self
                .nodes
                .loans
                .get(&x)
                .is_some_and(|l| !l.base.is_disjoint(own))
    }
}

impl Ctx {
    /// Whether `h` is storage handed to this code that only gains, so that what a store puts
    /// there is judged where it lands: handler storage, what lies below it and capability state.
    /// A parameter's stand-in is judged at the exits alone, whatever its value points to there
    /// (`leave_unit`).
    pub(super) fn only_gains(&self, h: usize) -> bool {
        self.handler_storage(h)
            || self.self_stands.contains(&h)
            || self.seam_position(h) && self.locals[h].kind != LocalKind::Referent
    }

    /// What an op result of capability `info`, or a store its clause makes through an `&mut`
    /// argument, may borrow of the instance, of what `r` says it may (`declared_result`): its
    /// state, what its fields borrow, or the state of a Δ_inst capability (that capability's own
    /// state where its Δ_inst is not in scope here).
    fn op_deps(&self, flow: &Flow, info: &CapInfo, r: OpResult) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        if r.state {
            out.extend(info.state.or(info.node));
        }
        if r.deps
            && let Some(n) = info.node
        {
            out.extend(flow.origins(n).iter().copied());
        }
        if r.inst {
            // A capability parameter's Δ_inst is unknown: its node stands for each instance.
            let found = self.states_of(&info.reach);
            if info.results.is_none() || found.len() < info.reach.len() {
                out.extend(info.state.or(info.node));
            }
            out.extend(found);
        }
        out
    }
}

/// R-Call: a call's edges come from the declared kinds of the capabilities passed; through
/// capability `i` only from the ops `callee`'s summary may abort or pause through
/// (`InstSummary::aborts`, `InstSummary::pauses`), or from any op without one.
pub(super) fn call_eff(
    caps: &[CapInfo],
    callee: Option<&InstSummary>,
    reach: Reach,
    shield: Option<Level>,
) -> Eff {
    let mut e = Eff::default();
    for (i, c) in caps.iter().enumerate() {
        if c.level != OPAQUE {
            e.atoms.insert((c.sig.atom(), c.level));
        } else {
            // An owner's capability is a local handler whose backings in view were charged
            // where it was made, but one whose backing is not in view runs a backing nothing
            // here knows: its `use_row`'s `Alloc` is charged here, outside every handler
            // (R-Owner clause 7).
            e.atoms.extend(c.use_row.iter().map(|a| (a.clone(), OUTER)));
        }
        let sh = shields(shield, c.level);
        let ops = callee.and_then(|s| s.abort_ops(i));
        let a_why = c.kinds_cause(ops.as_ref(), ONLY_A, sh);
        let pauses =
            |op: &str| callee.is_none_or(|s| s.pauses.get(&i).is_some_and(|o| o.contains(op)));
        let ed = Edges {
            a: !a_why.is_empty(),
            s: (c.sig.kinds.iter()).any(|(op, k)| op_edges(*k, sh).s && pauses(op)),
        };
        let raise = c.raises_through(ops.as_ref());
        enter_cap(&mut e, c, (ed, raise), || a_why, None);
        // Beside the pause, which `enter_cap` tells alone: a round that learns the callee pauses
        // takes back no cause of an earlier one.
        if ed.s && c.sig.sched {
            e.schedule(c.cause(Narrowing::Attr(BoundAttr::Quiet)));
        }
        for (op, k) in &c.sig.kinds {
            let mut ed = op_edges(*k, sh);
            ed.a &= ops.as_ref().is_none_or(|o| o.contains(op.as_str()));
            ed.s &= pauses(op);
            e.take(c, op, ed);
        }
        // The ops the callee may abort through run their clauses there, escapes and all.
        if ed.a {
            c.escape_into(ops.as_ref(), &mut e);
        }
        // The callee's cleanup may suspend on what it is given here (R-FrameAlloc clause 8).
        if callee.is_some_and(|s| s.cleanup_on.contains(&i)) {
            e.cleanup_on.extend(c.entered());
        }
    }
    // What runs here with no capability runs wherever its caller's caller is (R-NoAmbient).
    e.charge_reach(&reach, OUTER);
    e
}

/// R-Footprint clause 4: an `&mut` argument for a parameter behind which the callee
/// changes no shape (`keeps`) leaves every shape it reaches as it was.
fn keeps_shapes(ty: &Ty, keeps: Option<&bool>) -> bool {
    matches!(ty, Ty::Borrow(Mutability::Mut, ..)) && keeps == Some(&true)
}

/// Whether argument `e`'s value is a closure literal: `e`, or the tail of the blocks it is
/// (the elaboration's `{ || … }`). A `held` argument must be one (R-Held clause 4), whose
/// `copy` captures are copied there, after the blocks' statements ran.
fn literal_value(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Closure { .. } => true,
        ExprKind::Block(b) => b.tail.as_deref().is_some_and(literal_value),
        _ => false,
    }
}

/// The ways out where private code is supplied `c` installed outside a `Panic` that halts, and
/// an abort through that `Panic` is why `need` wants `c` inside it: a task that may panic, which
/// needs no such order once its `Panic` is known to halt. `public`: the callee, where it is
/// `pub` (whose own `Panic` is judged so already, R-Bound clause 4).
fn halting_inside(
    need: &Narrowing,
    public: Option<&str>,
    (params, got): (&[CapParam], &[CapInfo]),
    c: &CapInfo,
) -> String {
    let Narrowing::Inside(Inside::Name(n)) = need else {
        return String::new();
    };
    let panic = (params.iter().zip(got)).find(|(p, d)| {
        p.name == *n && p.infers_halt() && d.sig.kinds.get("panic") == Some(&Kind::Terminal)
    });
    match (panic, public) {
        (Some((p, d)), None) => {
            let name = |c: &CapInfo| c.handler.as_deref().map_or(c.sig.key(), str::to_string);
            format!(
                "; install `{}` outside `{}`, or declare `{{panic: terminal}}` for the `{}` of the function whose task needs this",
                name(d),
                name(c),
                p.effect,
            )
        }
        _ => String::new(),
    }
}

/// The values the constraints `why` leave unguarded at an abort (R-Edge, W-ExplicitDrop),
/// each once, as what it is owed as (`linear`) and `` `x: T` ``, when every one is such a
/// failure in the callee's own body; `None` otherwise.
fn unguarded_across(why: &[&Constraint]) -> Option<Vec<(&'static str, String)>> {
    let mut vals = Vec::new();
    for k in why {
        let u = k.unguarded.as_ref().filter(|_| k.root.is_none())?;
        let owed = if k.rule == Rule::Edge {
            "linear"
        } else {
            "needs-drop"
        };
        let v = (owed, format!("`{}: {}`", u.name, u.ty));
        if !vals.contains(&v) {
            vals.push(v);
        }
    }
    Some(vals).filter(|v| !v.is_empty())
}

/// The executors that `c` forwards to, each with what a task entering `d` depends on for an S or
/// A edge there: all that such a task holds once the `with` of `c` ended (R-Held clause 8).
pub(super) fn forwarded_edges(
    ctx: &Ctx,
    c: &CapInfo,
    d: &CapInfo,
) -> Vec<(usize, BTreeSet<usize>)> {
    if c.forwards.is_empty() {
        return Vec::new();
    }
    let e = call_eff(std::slice::from_ref(d), None, Reach::default(), None);
    (c.forwards.iter())
        .map(|&on| (on, edge_nodes(ctx, &e, on)))
        .filter(|(_, deps)| !deps.is_empty())
        .collect()
}

/// The instance nodes of the capabilities in view through which a task's body `e` may take an
/// S or A edge, other than its executor `x` (R-Held clause 8): those it may suspend on, and
/// those it enters with an op that may abort at a level it aborts to. Capability parameters
/// share a level, so for an A edge each entered one that may abort counts.
fn edge_nodes(ctx: &Ctx, e: &Eff, x: usize) -> BTreeSet<usize> {
    (ctx.scope_caps().map(|(_, k)| k))
        .filter(|k| k.uid != x)
        .filter(|k| {
            e.susp_on.contains(&k.uid)
                || (e.aborts.contains(&k.level)
                    && e.enters.contains(&k.uid)
                    && !k.kinds_cause(None, ONLY_A, false).is_empty())
        })
        .filter_map(|k| k.node)
        .collect()
}
