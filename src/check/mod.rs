//! The Core W checker.
//!
//! Every function, handler and drop glue is checked once, by its body instance, under bounds on
//! its capability parameters (R-Bound). Its summary is computed there over those parameters, and
//! each call instantiates it with the capabilities it supplies. Edges come from the declared
//! kinds of the capabilities in Δ (R-Call), never from handler identity.
//!
//! Liveness is precomputed once per program (`live`): a value is live after a point if code
//! evaluated later in its code unit names it (a `loop` body's names throughout the body), it is
//! a pending operand its parent has not consumed, or it is owned and must still be destroyed.
//!
//! Instances are checked in rounds (`driver`): a call uses the callee's summary of the previous
//! round, and a caller is checked again whenever a summary it used changes. Each instance check
//! is a function of its unit, the declarations and the summaries it reads, memoised across
//! runs (`memo`, `report`).

mod apart;
mod array;
mod atoms;
mod beliefs;
mod block;
mod builtins;
mod bytes;
mod calls;
mod capsig;
mod carrier;
mod cause;
mod diag;
mod droprow;
mod drops;
mod dynbox;
mod edges;
mod embedded;
pub(crate) use embedded::{Embedded, facts as embedded_facts};
mod eff;
mod entry;
mod expr;
mod facts;
mod factstate;
mod flow;
mod footprint;
mod gates;
mod handlers;
mod holders;
mod publish;
mod tywalk;
use publish::{explain, graph};
mod ifacetext;
mod index;
mod init;
mod kept;
impl<'p> UnitScope<'p> {
    /// The scope of `s`'s drop glue `d`: the struct's type parameters, each at most `destruct`
    /// (an instance with a linear argument is linear and runs no glue, R-Kinds clause 5) and
    /// bounded `drops {c̄}` by the glue's capability parameters `c̄`, with which the glue
    /// destroys their values; each instance's arguments are checked against what it supplies
    /// them (R-DropRow clause 16, `glue_instance`). Those in `kept` (`facts::kept_tparams` of
    /// `c̄`) are marked so: an op the glue hands a value of one to may write behind its `&`.
    pub(super) fn glue_scope(s: &'p StructDecl, d: &'p DropDecl, kept: &[String]) -> UnitScope<'p> {
        let drops: Vec<(String, Span)> =
            (d.caps.iter()).map(|c| (c.name.clone(), c.span)).collect();
        let tparams = (s.tparams.iter())
            .map(|tp| {
                let mut tp = tp.clone();
                tp.bound.kept |= kept.contains(&tp.name);
                if tp.bound.sort != ParamSort::Region {
                    tp.bound.drops = Some(drops.clone());
                    if tp_destr(&tp) == Destr::Linear {
                        tp.bound.destr = Some(Destr::Destruct);
                    }
                }
                tp
            })
            .collect();
        UnitScope {
            tparams: ScopeTParams::owned(tparams),
            caps: &d.caps,
            ..UnitScope::default()
        }
    }
}

#[cfg(test)]
mod laws;
mod led;
mod live;
mod loans;
mod loanstate;
mod overrides;
mod units;
use units::consts::EvalSlot;
pub(crate) use units::handles::HandleUse;
use units::{declared, driver, memo};
mod names;
mod path;
mod places;
use places::Leaving;
mod points;
mod probe;
mod raw;
mod reentry;
mod reflect;
mod shared;
mod sigtext;
mod simd;
mod summary;
mod targets;
mod tasks;
mod types;
mod unit;
mod unseen;
mod unused;
mod value;
mod vecset;
mod view;
mod walk;
mod wf;
mod wire;
pub(crate) use wire::{decode_facts, encode_facts, encode_run_facts, run_facts};
mod withfacts;

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use crate::bound::{Bound, Charge, Effects, Names};
use crate::conform::{Edge, Point};
use crate::prelude;
use crate::print;
use crate::syntax::*;
use crate::syntax::{Ground, GroundAtom};

pub use atoms::Atom;
use atoms::*;
use calls::ArgTypes;
use capsig::*;
use cause::*;
pub use diag::*;
use driver::Driver;
pub use dynbox::dyn_capture_names;
use edges::{ArgParts, Met, NO_ARGS, NO_NODES, Runs, Use};
use edges::{Released, ScopeEnd};
use eff::*;
pub use explain::{Explanation, explain, explain_types};
pub use probe::TypedExpr;
use probe::{LineProbe, Probe, Records, SiteProbe};
use summary::*;
use tasks::{BesideTasks, CodeArgs, Entered, PutBy, Ran, Written, beside_at, export_beside};
use tywalk::*;
use value::*;

use flow::*;
use led::Led;
use path::{Footprint, ParamFoot, Root, Step};
use places::Site;
use shared::Shared;
use targets::Landed;
use unseen::{Acts, Unseen};

/// What a `fn` or handler instantiation supplies to its type parameters' `drops` bounds: its
/// capability arguments by parameter name, and for a function the type parameters its body
/// destroys (an undeclared bound is checked only for those); and the region its `_` is at the
/// instantiation, which its `canon` bounds resolve in (R-Canon clause 8).
type Supplied<'a> = (
    &'a [(&'a str, &'a CapInfo)],
    Option<&'a BTreeSet<String>>,
    &'a str,
);

/// The type arguments of one use (W-TypeArity, R-TypeBound): as written, each at its span, or
/// those inside a type, each at the type's.
#[derive(Clone, Copy)]
enum TypeArgs<'t> {
    Written(&'t [(Ty, Span)]),
    InType(&'t [Ty]),
}

impl<'t> TypeArgs<'t> {
    fn len(self) -> usize {
        match self {
            TypeArgs::Written(ts) => ts.len(),
            TypeArgs::InType(ts) => ts.len(),
        }
    }
    fn ty(self, i: usize) -> &'t Ty {
        match self {
            TypeArgs::Written(ts) => &ts[i].0,
            TypeArgs::InType(ts) => &ts[i],
        }
    }
    /// Where argument `i` is reported: its own span, else `use_span`.
    fn at(self, i: usize, use_span: Span) -> Span {
        match self {
            TypeArgs::Written(ts) => ts.get(i).map_or(use_span, |(_, s)| *s),
            TypeArgs::InType(_) => use_span,
        }
    }
}
use crate::fxhash::{FxMap, FxSet};
pub use declared::InterfaceReader;
pub(crate) use graph::{report_and_graph, run_graph};
use handlers::OpProvider;
pub use handlers::plain_writes;
pub use ifacetext::{
    Change as InterfaceChange, HEADER as INTERFACE_HEADER, Holds as InterfaceHolds,
    Hunk as InterfaceHunk, InterfaceItem, ItemInterface, Line as InterfaceLine,
    Order as InterfaceOrder, OrderOf as InterfaceOrderOf, Part as InterfacePart,
    diff as interface_diff, entries as interface_entries, file_text as interface_file_text,
    fixed_answer, fn_mark as interface_fn_mark, render as render_interface,
    row_entry as interface_row_entry, rows as interface_rows, same_header as interface_same_header,
    with_entry as interface_with_entry,
};
use index::*;
pub use index::{
    Alias, CANON_LIMIT, CanonCap, ClaimCmp, ClaimRange, ClaimValue, Claims, ConstGraph, FnClaims,
    Index, LAYOUT, Literals, ReflField, ReflVariant, Relation, Resolved, Role, TParams,
    growing_supplies, match_pattern, never_null,
};
use kept::*;
use live::*;
pub(crate) use memo::disk::{Certificates, Persisted, certificate_key};
pub use memo::{Prior, Read, UnitName};
pub use names::ItemSet;
use names::{NameMap, NameSet};
use places::STATE_WHOLE;
use reentry::{Holder, beside_closures};
pub use sigtext::fn_header;
pub use unused::caps_named;
use vecset::{VecMap, VecSet};
use view::View;
use walk::*;
pub use walk::{
    FreeMemo, any_expr, clause_may_answer, drives_outside_tail, free_names, free_names_of,
    passes_answer, reads_at_exit, tail_drives, walk_block, with_free_names,
};
pub(crate) use walk::{Node, walk_nodes};
use withfacts::{AtExit, WithSite, renamed};

struct Checker<'p> {
    idx: Index<'p>,
    /// The program's `const` graph (W-Const, R-Comptime clause 2), when it has a `const` or
    /// names one.
    const_graph: Option<ConstGraph<'p>>,
    /// The program's liveness facts, shared with a later check of the program filled with
    /// other values (`memo::Skeleton`).
    live: Arc<Liveness>,
    /// Diagnostics of what is being checked: one instance, or the declarations.
    diags: Vec<Diag>,
    /// The residual row of the function body instance checked last (R-Residual), left like
    /// `diags` for its memo entry.
    residual: BTreeSet<Atom>,
    /// The sites of the built-ins and `par`s that charge ground atoms where they run
    /// (R-GroundCharge): a ground atom whose site is one, outside a bound, is reported as R-GroundCharge.
    ground_sites: HashSet<Span>,
    /// What the instance checked last gave the nodes a run or lowering reads (`Literals`), left
    /// like `diags` for its memo entry.
    literals: Literals,
    /// Each diagnostic of `diags` by (rule, span, message): a second failure there adds its
    /// blame to the first.
    seen: FxMap<(Rule, Span, String), usize>,
    /// Each R-Loan diagnostic of `diags` by the ended loan it reports (where the loan was taken,
    /// where it ended): a later use of that loan, or of one a use reported here ended, is the
    /// same mistake (`report_ended_loan`). Cleared with `seen`.
    loan_reports: FxMap<(Span, Span), loans::LoanReport>,
    /// The call whose closure's body is being run (`run_closure_here`).
    run_at: Option<Span>,
    /// Inside a ghost check (drop-glue `get` atoms, loop iterations before the fixpoint):
    /// nothing is reported and no instance is created.
    mute: u32,
    /// While a `with`'s arguments are checked: the region an owner field's argument brings to
    /// the instance (R-Home clause 15), which moving its binder there does not end.
    moving_home: Option<String>,
    /// Facts every diagnostic reported now needs besides its own (R-Bound): set while checking
    /// code that runs only while they hold, as `new`'s destruction of its value on an aborted
    /// allocation (`Checker::under`).
    under: Vec<Fact>,
    /// The value the panic sites checked now own: `gen_set`'s, or a store's through a `Gen`
    /// node while its place's generation checks run (R-Edge clause 11, `own_operand`).
    site_owns: Option<(ExprInfo, String)>,
    /// Inside `clause_with_ty`'s probe of a handler's clauses: the first concrete type an
    /// abstract answer `R` met, which fixes the answer type (R-Clause's τ_R).
    answer_hint: Option<Option<(Ty, Span)>>,
    /// What the instance being checked may read beside the program and what it read, lent by
    /// the driver for the check (`check_declarations`, `check_instance`; `view::View`).
    view: View<'p>,
    /// How many region identities of each name the code unit being checked has made, so a
    /// later binder of the name gets a fresh one (R-Home); per check, so a recheck makes the
    /// same identities (they key drop glue instances).
    region_names: HashMap<String, usize>,
    /// Capability instance uids handed out in the code unit being checked.
    next_uid: usize,
    /// The capability instances, by uid, the code unit being checked has resolved or supplied
    /// implicitly: a capability argument, a perform's receiver, a destruction's or a canonical
    /// guard's lexical supply (R-UnusedCap).
    supplied: HashSet<usize>,
    /// Value types of the `abort`s in the `fallible` clauses being checked, innermost last.
    abort_tys: Vec<Ty>,
    /// What the `resume` and `abort` values of the clauses and `finally` blocks being checked
    /// may borrow, innermost last (closures in them add to their entry).
    handed: Vec<Handed>,
    /// Records what the checker believes at one line (`explain`) or the run-order edges the
    /// check visits (`run_graph`); `None` otherwise.
    probe: Option<Box<probe::Probe<'p>>>,
    /// The innermost expression being checked: the point code it runs runs at, as the
    /// interpreter's `M::point` names it (`crate::conform`).
    at: Option<ExprId>,
    /// While code runs as a trial (`trial`): the failures it found, which are counted and
    /// reported nowhere.
    trial: Option<u32>,
    /// The capability parameters' uids of the body instance being checked under inferred
    /// bounds, which its failures' causes may name (R-Bound).
    unit: Option<Vec<usize>>,
    /// In a function's body instance under inferred bounds: each capability parameter (by uid)
    /// whose own token the body holds across a migration by that capability alone, with the
    /// migration's fact. Whether the token may move is the caller's to check, with the
    /// capability it supplies (`InstSummary::holds_tokens`, R-Migrate).
    token_holds: Option<BTreeMap<usize, Fact>>,
    /// In a body instance under inferred bounds (a function's or a handler's): each capability
    /// parameter or Δ_inst capability (by uid) whose `Free` a frame chunk holds across a move
    /// of that frame, and whether that frame is a clause run nested above a driving one, with the
    /// move's fact (`defer_frame_hold`). Whether that `Free` may move is the caller's or `with`'s
    /// to check, with the capability it supplies (R-Migrate).
    frame_holds: Option<BTreeMap<(usize, bool), Fact>>,
    /// In a body instance under inferred bounds (a function's or a handler's): each capability
    /// parameter or Δ_inst capability (by uid) an abort through which code on its path carries,
    /// across a move of the task, a value only the code supplying it sees (a `fallible` clause's
    /// `abort` value), with the move's fact (`defer_abort_hold`). Whether that value may move is
    /// the caller's or `with`'s to check, with the capability it supplies (R-Migrate).
    abort_holds: Option<BTreeMap<usize, Fact>>,
    /// The capabilities (by uid) the unit being checked enters, and the callback parameters it
    /// calls, beside what writes region storage, one of the two in a task that may run on another
    /// thread, a closure's own parameters among them (`note_beside_tasks`, R-Spawn clause 28).
    beside_tasks: BesideTasks,
    /// Where the drop glue checked now stores a borrow in what outlives it (`glue_store`):
    /// R-Store, unless its exit says of a shape that it stored there.
    glue_stores: BTreeSet<Span>,
    /// In a function's body instance, or a clause's check (`check_clause`): each callback
    /// parameter (by name) an abort out of whose closure code on its path carries across a move
    /// of the task, with the move's fact (`defer_callback_abort`). What that abort carries is the
    /// caller's or perform site's to judge, against the closure it supplies
    /// (`CallbackSummary::aborts_held`, `ClauseCheck::aborts_args`, R-Migrate clause 10).
    cb_abort_holds: Option<BTreeMap<String, Fact>>,
    /// The code unit whose body instance is being checked (R-FrameAlloc's cycle test).
    checking: Option<Unit<'p>>,
    /// Where the code checked takes an edge through an op that nothing written there names, how
    /// it comes to it: per place, each op and what tells of it (`record_way`, `record_inside`).
    ways: HashMap<Span, Vec<(String, eff::Told)>>,
    /// What the declaration or body instance being checked has in scope.
    scope: UnitScope<'p>,
    /// The `comptime for` binders in scope, innermost last, and the variant views of the
    /// by-borrow variant `match`es (W-FieldLoop).
    reflect: reflect::ReflectScope,
    /// The cancel flag of a watched check (`Watch`), read at every expression and written type
    /// (`poll_cancel`).
    cancel: Option<&'p AtomicBool>,
    /// The loops whose fixpoints are being computed, outermost first (`check_loop`).
    loop_frames: Vec<LoopFrame>,
    /// While a loop's fixpoint is computed: the last run of each loop inside it, by site, from
    /// which the run of that loop in the next pass starts.
    loop_runs: HashMap<LoopSite, LoopRun>,
    /// The passes run since the outermost loop being checked began, its nested loops' passes
    /// included (`check_loop`, bounded by `LOOP_PASSES`).
    loop_passes: usize,
    /// Each closure literal's body, by its block's id, shared by every check of the literal in
    /// this unit: a loop inside it has one site wherever a call runs it, and a pass that checks
    /// the literal again finds it. Never an address: a guard's frame holds a copy of its block
    /// that is freed when the frame pops, and its addresses are then reused (decision 743).
    closure_bodies: HashMap<BlockId, Rc<Block>>,
    /// The expressions in a condition's position, each `if` marking its own as it checks it
    /// (`Checker::mark_cond`): where a comparison or an `if` is a `Cond` node.
    conds: HashSet<ExprId>,
    /// The operands that lead an `if`'s condition and are no value facts name, by span
    /// (`Checker::note_lead_test`): what R-EntryFact offers to bind (`Rewrite::Bind`).
    lead_tests: HashMap<Span, facts::operands::LeadTest>,
    /// The summaries callers of the program's declared `pub fn`s read: their committed entries
    /// (R-Interface), each read back on its first use (`declared_summary`), by name; `None` for
    /// a name with no entry or one that does not read back.
    declared: std::cell::RefCell<FxMap<&'p str, Option<std::sync::Arc<summary::InstSummary>>>>,
    /// The closure literals being checked as `held` arguments of a perform, the only place a
    /// `move(…)` list is written (R-Held clause 4).
    held_lits: Vec<ExprId>,
    /// The arguments being checked for `held` parameters of a perform that makes them tasks,
    /// whose literal's copies the perform's later arguments may not end (`AtLiteral::copies`).
    held_spots: Vec<ExprId>,
    /// The borrows a closure literal lowered to a struct takes of its captures (the fields of a
    /// `Clo__` literal, surface.md §10), named as the closure's in an R-Loan report.
    closure_captures: HashSet<ExprId>,
    /// The expressions of a method call's receiver `x.m(…)` that may take its loan
    /// (`loans::receiver_spine`), with the call: an R-Loan report names that loan by the call,
    /// which borrows the receiver though the text has no `&` (`Receiver`).
    receivers: HashMap<ExprId, loanstate::Receiver>,
    /// The `&mut` a store being checked takes for its value, with what alone may hold the value
    /// it replaces (`replaced_holders`): in a loop, that one is the last pass's.
    replacing: Option<(ExprId, BTreeSet<usize>)>,
    /// The expressions a `Group` may be (R-Held clause 11): an argument for an op parameter or
    /// handler field of type `Group`, `slot_group_close`'s group, a clause's result for an op
    /// that returns one, and the tails of a block, `if` or `unsafe` block among them.
    group_spots: HashSet<ExprId>,
    /// The glue instances whose destroyed arguments the destruction being checked has checked
    /// (`glue_checks`), empty outside one.
    glue_checked: crate::fxhash::FxSet<droprow::GlueChecked<'p>>,
    /// The answers of the type queries asked through `Checker::type_answer` under the type
    /// parameters in scope: a point asks them of every local live there.
    ty_answers: std::cell::RefCell<TyAnswers>,
    /// `view_as`'s signatures, by the address of the signature viewed, which each entry keeps
    /// alive so no other takes its address, and the effect it is viewed as: a view reads the
    /// signature and the effect's ops alone. Dropped at each unit's start.
    viewed: RefCell<ViewedSigs>,
    /// The nested generic types `check_ty_wf_in` found well-formed with nothing to report or
    /// record (`WfMemo`).
    wf_memo: WfMemo<'p>,
    /// How many reports and reads a skipped walk would miss have been made (`err_blamed`,
    /// `reach_canons`, a bound resolving a `reflect` or `canon`): a walk of a type that made
    /// none is kept in `wf_memo`.
    wf_marks: std::cell::Cell<u64>,
    /// The glue regions the drop row walk running has read, `None` once it read anything a
    /// kept row may not depend on (`View::keep_drop_row`).
    drop_walk: Option<Vec<&'p StructDecl>>,
    /// In a debug build, while a silent clause check that `clause_with_ty` may skip runs (its
    /// precheck's, and the skipped one run anyway): what it read of `view`, in order
    /// (`view::QuietRead`, `Checker::skip_repeat`).
    #[cfg(debug_assertions)]
    quiet_reads: Option<Vec<view::QuietRead<'p>>>,
}

/// Types found well-formed (W-Type, W-TypeArity, R-TypeBound) by a walk that reported and
/// recorded nothing, with or without a `Ctx` to resolve regions in, under the type parameters
/// in scope in the unit being checked: each level of a nested generic type is walked once, not
/// again by each enclosing type holding it (`Option<…<Int>…>`'s `Some(…Some(1)…)` asked each
/// level's type of every subexpression, a cube in the depth).
#[derive(Default)]
struct WfMemo<'p> {
    stamp: u64,
    unit: Option<Unit<'p>>,
    ok: [FxSet<Ty>; 2],
}

/// Whether the well-formedness of `ty` depends on nothing but itself and the type parameters in
/// scope (`WfMemo`): homeless named types and type parameters over plain types.
fn wf_plain(ty: &Ty) -> bool {
    match ty {
        Ty::Named(_, None, args) => args.iter().all(wf_plain),
        Ty::Param(_) | plain_ty!() => true,
        Ty::Named(_, Some(_), _)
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
        | Ty::NewQueue
        | Ty::Fd
        | Ty::Group
        | Ty::Atomic(_)
        | Ty::Mutex(_)
        | Ty::Slots(..)
        | Ty::NewSlots
        | Ty::Answer(_)
        | Ty::Owner(..)
        | Ty::Fn(_)
        | Ty::Dyn(..)
        | Ty::Array(..) => false,
    }
}

/// The unwind payload of a check whose `Watch` cancelled it (`Checker::poll_cancel`), caught by
/// `Driver::check_program_cancellable`, which discards the run.
struct Cancelled;

/// The type queries `Checker::type_answer` keeps the answers of.
#[derive(Clone, Copy)]
enum TyQuery {
    Linear,
    NeedsDrop,
    MustDestroy,
    Copy,
    Fix,
    Portable,
    CarriesBorrow,
    HasMutBorrow,
    Releases,
}

impl TyQuery {
    /// Its pair of bits in an answer word: (known, value).
    fn bits(self) -> (u32, u32) {
        (1 << (2 * self as u32), 2 << (2 * self as u32))
    }
}

/// `Checker::viewed`: per address of a viewed signature, each effect it was viewed as with the
/// signature viewed and the view.
type ViewedSigs = crate::fxhash::FxMap<usize, Vec<(Box<str>, Rc<CapSig>, Rc<CapSig>)>>;

/// Type query answers by type, each a pair of bits per `TyQuery` (known, value), under the type
/// parameters `tparams` they were asked under: an answer is a function of the type and those.
#[derive(Default)]
struct TyAnswers {
    /// The `ScopeTParams::stamp` of the type parameters they were asked under.
    stamp: u64,
    answers: FxMap<Ty, u32>,
}

/// The type parameters in scope (`UnitScope::tparams`), with each name's first position, so a
/// type walk finds one without a scan of them all (`tp_lookup`), and a stamp no other list of
/// them has had, renewed with every change, by which `type_answer` knows when its answers were
/// asked under these.
struct ScopeTParams<'p> {
    list: Cow<'p, [TypeParam]>,
    by_name: FxMap<String, usize>,
    stamp: u64,
}

fn tparams_stamp() -> u64 {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    NEXT.fetch_add(1, Ordering::Relaxed)
}

impl<'p> From<Cow<'p, [TypeParam]>> for ScopeTParams<'p> {
    fn from(list: Cow<'p, [TypeParam]>) -> Self {
        let mut by_name = FxMap::default();
        for (i, tp) in list.iter().enumerate() {
            by_name.entry(tp.name.clone()).or_insert(i);
        }
        ScopeTParams {
            list,
            by_name,
            stamp: tparams_stamp(),
        }
    }
}

impl Default for ScopeTParams<'_> {
    fn default() -> Self {
        Cow::Borrowed(&[][..]).into()
    }
}

impl std::ops::Deref for ScopeTParams<'_> {
    type Target = [TypeParam];
    fn deref(&self) -> &[TypeParam] {
        &self.list
    }
}

impl<'p> ScopeTParams<'p> {
    fn borrowed(list: &'p [TypeParam]) -> Self {
        Cow::Borrowed(list).into()
    }
    fn owned(list: Vec<TypeParam>) -> Self {
        Cow::<[TypeParam]>::Owned(list).into()
    }
    fn tps(&self) -> TParams<'_> {
        TParams::indexed(&self.list, &self.by_name)
    }
    fn push(&mut self, tp: TypeParam) {
        self.by_name
            .entry(tp.name.clone())
            .or_insert(self.list.len());
        self.list.to_mut().push(tp);
        self.stamp = tparams_stamp();
    }
    fn pop(&mut self) {
        if let Some(tp) = self.list.to_mut().pop()
            && self.by_name.get(&tp.name) == Some(&self.list.len())
        {
            self.by_name.remove(&tp.name);
        }
        self.stamp = tparams_stamp();
    }
}

/// The type and capability parameters in scope for the declaration or body instance being
/// checked, its region parameters' binder identities and whether it is `main`. A type
/// parameter's `drops` bound names capability parameters in `caps` (a code unit's own, or a
/// drop glue's, `UnitScope::glue_scope`); a struct's or enum's type parameters take none.
#[derive(Default)]
struct UnitScope<'p> {
    /// Owned while a field loop's binder names its field type (W-FieldLoop clause 2), and in
    /// drop glue, whose parameters are bounded by the glue's capabilities.
    tparams: ScopeTParams<'p>,
    /// Capability parameters in scope for `tparams` (for `fn`/`handler` drop bounds).
    caps: &'p [CapParam],
    /// Region parameter binder identities of the code unit (`name` ↦ `RegionId.name()`).
    rparam_ids: BTreeMap<String, String>,
    /// The region `_` and `caller` are in a unit the root supplies: `heap` in `main`, `ct` in a
    /// `const` initialiser (systems.md §12.2).
    root: Option<&'static str>,
    /// The `canon` declaration whose handler is being checked: its own requirement is the
    /// outermost one its handler's capabilities and arguments resolve under (R-Canon clause 5).
    canon_decl: Option<&'p CanonDecl>,
}

/// What one check of a program found: its diagnostics (empty when it is accepted), each
/// function's, handler's and drop glue's interface sorted by header (`weir interface`; rendered
/// on first use, `interfaces`), and each body instance's published summary. A function of the
/// program alone (core.md §3.7, *Rounds*), however much of it a reusing `report` reused.
pub struct Report {
    pub diags: Vec<Diag>,
    /// Rendered from `summaries` by the first `interfaces`.
    interfaces: std::sync::OnceLock<Vec<ItemInterface>>,
    /// The check's divergence call graph, when it built one: what rendering starts from.
    divergence: Option<Arc<Divergence>>,
    /// Per body instance, in discovery order: its unit, and its summary.
    pub summaries: Vec<(UnitName, Summary)>,
    /// Each instance check the rounds ran, in order, by unit (one entry per round that checked
    /// it).
    pub rechecked: Vec<UnitName>,
    /// The instance checks the run took from an earlier check instead of running: a reusing
    /// `report`'s from the earlier report, and any run's from the instance's own check in an
    /// earlier round, every read of which reads the same (`Driver::replay_last`).
    pub reused: usize,
    /// What the checks gave the nodes a run or lowering reads (`Literals`), of every instance
    /// checked or reused, whatever the program's verdict; `Analysis::accepted` reads them only
    /// for an accepted program.
    pub literals: Literals,
    memo: memo::Memo,
}

/// A body instance's published summary: what its callers read. Equality is the rounds'
/// (core.md §3.7, *Rounds*): it ignores the constraints' provenance.
#[derive(Clone)]
pub struct Summary(std::sync::Arc<memo::Entry>);

impl PartialEq for Summary {
    fn eq(&self, o: &Self) -> bool {
        self.0.summary == o.0.summary
    }
}

impl fmt::Debug for Summary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.summary.fmt(f)
    }
}

/// What a long-running check answers to: `cancel`, read before each instance check and inside
/// one at every expression and written type, and `progress`, told after each instance check.
#[derive(Clone, Copy)]
pub struct Watch<'a> {
    pub cancel: &'a AtomicBool,
    pub progress: &'a dyn Fn(Progress),
}

/// How far a check has gone: its round (core.md §3.7, *Rounds*; the first is 1), the instance
/// checks it has run over all rounds, and those the round has still queued, which later checks
/// in the round may add to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Progress {
    pub round: u32,
    pub checked: usize,
    pub queued: usize,
}

/// How many threads a check runs its rounds' instance checks on (`WEIR_CHECK_THREADS`,
/// docs/commands.md): one for a check with a probe (`--explain`).
pub fn threads() -> usize {
    *units::workers::THREADS
}

/// The check of `prog`, reusing every instance check of `reuse`, a report of what `Prior`
/// names, whose key is unchanged: its unit's declaration, the program's other declarations,
/// and the values of what it read (`memo`). Equal to a cold report but for `rechecked` and
/// `reused`. `None` when `watch`'s cancel becomes true during the check; `reuse` is left as it
/// was, for a later check.
pub fn report(
    prog: &Program,
    reuse: Option<(Prior<'_>, &Report)>,
    watch: Option<Watch<'_>>,
) -> Option<Report> {
    report_of(prog, None, reuse, None, watch).map(|(r, _, _)| r)
}

/// `report`, replaying besides the certified checks of an earlier process's run
/// (`persisted.certs`) whose program had the declarations of `prog`
/// (`persisted.key`, `certificate_key` of `prog`) and whose reads see the same values now: the
/// same report as a run that checks them, but for which checks it counts as run.
pub(crate) fn report_certified<'p>(
    prog: &'p Program,
    reuse: Option<(Prior<'_>, &Report)>,
    persisted: &'p Persisted<'p>,
    watch: Option<Watch<'p>>,
) -> Option<(Report, Option<Certificates>)> {
    report_of(prog, None, reuse, Some(persisted), watch).map(|(r, _, certs)| (r, certs))
}

/// `report`, but checking only the code units the items in `reach` declare and those their
/// checks read (`Driver::settle`), with the declarations: what `comptime` needs to decide which
/// `const`s it may evaluate (their reach checked clean). Its diagnostics are the full check's at
/// those units' items, since an instance check reads only the units it names; its memo keeps
/// the reusable checks of the other units for a later report. It prints no interfaces: a
/// later `report` reads only its memo. Returns the check's index too, to which the report's
/// literal widths move: the initialisers run with it.
pub fn report_reach<'p>(
    prog: &'p Program,
    reach: &ItemSet,
    reuse: Option<(Prior<'_>, &Report)>,
    watch: Option<Watch<'p>>,
) -> Option<(Report, Index<'p>)> {
    let (mut r, idx, _) = report_of(prog, Some(reach), reuse, None, watch)?;
    let idx = idx.with_literals(Cow::Owned(std::mem::take(&mut r.literals)));
    Some((r, idx))
}

fn report_of<'p>(
    prog: &'p Program,
    only: Option<&ItemSet>,
    reuse: Option<(Prior<'_>, &Report)>,
    persisted: Option<&'p Persisted<'p>>,
    watch: Option<Watch<'p>>,
) -> Option<(Report, Index<'p>, Option<Certificates>)> {
    let prev = reuse.map(|(prior, r)| (prior, r.memo.clone()));
    let (mut d, diags) =
        Driver::check_program_cancellable(prog, None, only, prev, persisted, watch)?;
    let certs = persisted
        .filter(|_| diags.is_empty())
        .map(|p| d.certificates(p.key));
    #[cfg(debug_assertions)]
    let rendered = only.is_none().then(|| d.interfaces_read_back());
    let (report, idx, _) = d.report(diags);
    #[cfg(debug_assertions)]
    if let Some(rendered) = rendered {
        assert!(
            rendered == report.render(prog),
            "interfaces rendered after the check differ from the check's own"
        );
    }
    Some((report, idx, certs))
}

/// How a program's declarations stand to an earlier program's (`declarations_edit`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclEdit {
    /// Equal but for function, extern, clause, `finally` and `const` initialiser bodies, and
    /// spelled alike (`Array[N] u8` is not `Array[4] u8`).
    Same,
    /// Every item in its place and spelled alike, some declaration changed: each check reading
    /// no changed declaration is kept (`memo::readers`).
    InPlace,
    /// An item added, removed or moved, a name the prelude declares changed, or a length
    /// spelled otherwise: no check is kept.
    Whole,
}

/// What the edit of `old` into `new` did to its declarations, which decides what a check of
/// `new` reuses of one of `old` (`report`).
pub fn declarations_edit(old: &Program, new: &Program) -> DeclEdit {
    memo::declarations_edit(old, new)
}

/// Whether `old` and `new` have the same declarations (`DeclEdit::Same`).
pub fn same_declarations(old: &Program, new: &Program) -> bool {
    declarations_edit(old, new) == DeclEdit::Same
}

#[cfg(test)]
thread_local! {
    /// How many times this thread rendered a report's interfaces (`Report::interfaces`).
    pub(crate) static INTERFACE_RENDERS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl Report {
    /// Each function's, handler's and drop glue's interface as its body instance's published
    /// summary leaves it, the prelude's left out, sorted by header, over `prog` (the program
    /// this reports on); rendered on the first call. A report of a reach (`report_reach`) has
    /// those of the units it checked alone.
    pub fn interfaces(&self, prog: &Program) -> &[ItemInterface] {
        self.interfaces.get_or_init(|| {
            #[cfg(test)]
            INTERFACE_RENDERS.with(|n| n.set(n.get() + 1));
            self.render(prog)
        })
    }

    /// A checker over `prog` with the index this report's check built.
    fn checker<'p>(&self, prog: &'p Program) -> Checker<'p> {
        let expansive = (self.memo.skeleton.as_ref()).map(|s| Arc::clone(&s.expansive));
        let idx = Index::with_parts(prog, expansive, self.divergence.clone());
        Checker::new(idx, None, None)
    }

    /// `interfaces`, rendered again.
    fn render(&self, prog: &Program) -> Vec<ItemInterface> {
        let units = (self.summaries.iter()).map(|(name, s)| (name, &*s.0.summary));
        self.checker(prog).interfaces_named(units)
    }

    /// Per body instance of `prog` (the program this reports on): the instances whose summaries
    /// its checks read, the units the divergence call graph runs from one whose divergence they
    /// read, each struct whose drop body's ghost atoms they took from the round's memo, and the
    /// initialisers of the `const`s whose values its item names. The edges along which an
    /// edit's re-check travels (a reusing `report`, or `comptime` evaluating a value again).
    pub fn reads(&self, prog: &Program) -> BTreeMap<UnitName, BTreeSet<Read>> {
        self.memo.reads(&Index::new(prog))
    }

    /// Function `f`'s residual row (R-Residual): what its body may do once every handler
    /// installed inside it has discharged its ops, with those handlers' ctor and clause rows.
    /// Computed for every function, bounded or not; `None` if `f` has no body instance.
    pub fn residual(&self, f: &str) -> Option<&BTreeSet<Atom>> {
        (self.summaries.iter())
            .find(|(u, _)| matches!(u, UnitName::Fn(n) if n == f))
            .map(|(_, s)| &s.0.residual)
    }
}

/// Every name W-Name keeps unique, with its declaration: the named items but bounds (checked
/// on their own), each enum followed by its variants.
pub(crate) fn namespace(prog: &Program) -> impl Iterator<Item = (&str, Span)> {
    prog.items().flat_map(item_namespace)
}

/// The names `item` declares there: its own and its variants', none for a limit.
fn item_namespace(item: ItemRef<'_>) -> impl Iterator<Item = (&str, Span)> {
    let variants = match item {
        ItemRef::Enum(e) => &e.variants[..],
        _ => &[],
    };
    let name = (item.name()).filter(|_| !matches!(item, ItemRef::Limit(_)));
    (name.map(|n| (n, item.span())).into_iter())
        .chain(variants.iter().map(|v| (v.name.as_str(), v.span)))
}

/// Whether `ty` mentions `Ty::Error`: a reported mistake, which matches every type.
fn has_error(ty: &Ty) -> bool {
    match ty {
        Ty::Boxed(_, t)
        | Ty::Borrow(_, t, _)
        | Ty::RRef(_, t)
        | Ty::Ptr(_, t)
        | Ty::Slice(t)
        | Ty::Gen(_, t)
        | Ty::Rc(_, _, t)
        | Ty::Atomic(t)
        | Ty::Mutex(t)
        | Ty::Cont(t, _)
        | Ty::Queue(t, _)
        | Ty::Slots(t, _)
        | Ty::Array(_, t) => has_error(t),
        Ty::Named(_, _, args) | Ty::Owner(_, _, args) => args.iter().any(has_error),
        Ty::Fn(f) | Ty::Dyn(_, _, _, f) => f.params.iter().any(has_error) || has_error(&f.ret),
        scalar_ty!() | Ty::Mem(_) | Ty::Param(_) => *ty == Ty::Error,
    }
}

/// Whether a value of type `ty` that reaches the `with`, or meets its answer `R`, fixes the
/// answer type (R-Clause clause 7). One mentioning a reported mistake tells nothing of it, and it
/// matches every body (`&mut *r` of `r: R` is an `&mut Error`); one mentioning `R` itself (`[r]`)
/// is no type `R` could be.
fn fixes_answer(ty: &Ty) -> bool {
    fn mentions_answer(ty: &Ty) -> bool {
        match ty {
            Ty::Answer(_) => true,
            Ty::Owner(_, _, ts) => ts.iter().any(mentions_answer),
            _ => ty.args().any(|(_, t)| mentions_answer(t)),
        }
    }
    *ty != Ty::Never && !has_error(ty) && !mentions_answer(ty)
}

/// Whether pool `pool` holds capability `c` of the code handing it on: `c` itself, or for an
/// `Alloc` or `Free`, one serving its region (R-TypeBound clause 7, R-DropRow clause 14). `c`
/// names a `drops` bound's capability, which supplies an instance's destruction only its
/// `Free` (`drops_supply`), so any capability freeing its region serves for it.
fn pool_holds(pool: &[CapInfo], c: &CapInfo) -> bool {
    let serves_free =
        |r: &str| (pool.iter()).any(|p| p.sig.role.frees() && p.sig.region.as_deref() == Some(r));
    pool.iter().any(|p| p.uid == c.uid)
        || c.sig.role.frees() && c.sig.region.as_deref().is_some_and(serves_free)
}

/// The entry of `Ctx::destroy_pools` for capability `name` held only as its `Free` (`note_pool`).
pub(super) fn held_as_free(name: &str) -> String {
    format!("{name} as Free")
}

/// The type of a value that may come from either of two places (`if` branches, a `with` body
/// and its clauses): `!` is below every type and `queue()` below every `Queue[T, k]`.
fn join_ty(a: &Ty, b: &Ty) -> Option<Ty> {
    match (a, b) {
        (Ty::Error, _) | (_, Ty::Error) => Some(Ty::Error),
        (Ty::Never, x) | (x, Ty::Never) => Some(x.clone()),
        (Ty::NewQueue, q @ Ty::Queue(..)) | (q @ Ty::Queue(..), Ty::NewQueue) => Some(q.clone()),
        (Ty::NewSlots, q @ Ty::Slots(..)) | (q @ Ty::Slots(..), Ty::NewSlots) => Some(q.clone()),
        _ => bound_ty(a, b),
    }
}

/// Whether `got` may stand for `want` at a position of variance `v`, with `!` and `{error}`
/// below every type: `!` stands for any type where the value is read, and admits only `!`
/// where one is bound (a clause parameter binds what its op was passed).
fn admits_at(v: Variance, want: &Ty, got: &Ty) -> bool {
    let bottom = match v {
        Variance::Co => *got == Ty::Never,
        Variance::Contra => *want == Ty::Never,
        Variance::Inv => false,
    };
    bottom || has_error(want) || has_error(got) || v.admits(want, got)
}

/// Whether a value of type `got` may stand where `want` is expected: a fresh queue or slot
/// table stands for one of any element type.
fn admits(want: &Ty, got: &Ty) -> bool {
    let fresh = (*got == Ty::NewQueue && matches!(want, Ty::Queue(..)))
        || (*got == Ty::NewSlots && matches!(want, Ty::Slots(..)));
    fresh || admits_at(Variance::Co, want, got)
}

/// What a type error between two types differing only in `dyn` boxes' `+ &` adds (R-Dyn clause
/// 9, decision 9955): the marked and unmarked box types do not convert either way.
const DYN_MARKED_FOR_OWNED: &str = "a box marked `+ &` may hold borrows, where the type \
    expected holds none (R-Dyn clause 9): if the closure captures no borrow, drop `+ &` from \
    the box's type; if it does, write `+ &` on the type expected too";
const DYN_OWNED_FOR_MARKED: &str = "an unmarked box is not one marked `+ &`, and neither \
    converts to the other (R-Dyn clause 9): write `+ &` where the box's type is first written \
    (the function returning it, the `let` or the field), or drop it from the type expected";

/// The mutability of the view `want` asks for where `&a` (`&mut a` for `Mut`) of an array type
/// `a` is found: `want` is `&Slice T` or `&mut Slice T` of `a`'s element, and `&mut a` for an
/// `&mut` one, so `array_view` or `array_view_mut` of the borrow stands for it.
fn viewed_as(want: &Ty, got: Mutability, a: &Ty) -> Option<Mutability> {
    let (Ty::Borrow(m, w, _), Ty::Array(_, e)) = (want, a) else {
        return None;
    };
    if !matches!(&**w, Ty::Slice(_)) {
        return None;
    }
    let view = Ty::Borrow(*m, Box::new(Ty::Slice(e.clone())), None);
    (admits(want, &view) && (got.is_mut() || !m.is_mut())).then_some(*m)
}

/// R-Owner: an unbranded owner `got` moved where `want` names the region it is to own (an
/// owned struct's owner field, a handler's) opens that region: it takes `want`'s brand.
fn opened<'t>(want: &Ty, got: &'t Ty) -> Cow<'t, Ty> {
    match (want.owner_brand(), got) {
        (Some(r), Ty::Owner(_, None, _)) => Cow::Owned(got.branded(r)),
        _ => Cow::Borrowed(got),
    }
}

/// The least type that admits both (`Ty::same`), at any depth.
fn bound_ty(a: &Ty, b: &Ty) -> Option<Ty> {
    bound(Variance::Co, a, b, false)
}

/// At a covariant position the least type admitting both, at a contravariant one the greatest
/// both admit, at an invariant one either if they are equal; below a constructor, each
/// argument at its position's variance (`Position::variance`). Below a position written through
/// (`written`, `Ty::admits_at`) owners of two brands, or two unbranded lists, have no bound.
fn bound(v: Variance, a: &Ty, b: &Ty, written: bool) -> Option<Ty> {
    if a.cont_answer_origins() != b.cont_answer_origins() {
        return None;
    }
    let a_admits = || a.admits_at(b, written);
    let b_admits = || b.admits_at(a, written);
    let found = match v {
        Variance::Inv => return a.equiv(b).then(|| a.clone()),
        Variance::Co if a_admits() => Some(a),
        Variance::Contra if b_admits() => Some(a),
        Variance::Co if b_admits() => Some(b),
        Variance::Contra if a_admits() => Some(b),
        _ => None,
    };
    if let Some(t) = found {
        return Some(t.clone());
    }
    match (a, b) {
        (Ty::Owner(c, r, x), Ty::Owner(d, q, y)) if c == d => {
            // An owner from either place carries both release lists; one consumed in either
            // place releases only what both admit. Of two brands, a value from either place
            // has neither (R-Owner); a binder in either place names neither.
            let brand = match (r, q) {
                _ if r == q => r.clone(),
                _ if written => return None,
                (Some(_), Some(_)) if v == Variance::Contra => return None,
                _ if v == Variance::Co => None,
                _ => r.clone().or_else(|| q.clone()),
            };
            if written && brand.is_none() {
                return None;
            }
            let ts = if v == Variance::Co {
                x.iter()
                    .chain(y.iter().filter(|t| !x.contains(t)))
                    .cloned()
                    .collect()
            } else {
                let mut ts: Vec<Ty> = x
                    .iter()
                    .filter(|t| y.iter().any(|u| u.same(t)))
                    .cloned()
                    .collect();
                ts.extend(
                    y.iter()
                        .filter(|t| !x.contains(t) && x.iter().any(|u| u.same(t)))
                        .cloned(),
                );
                ts
            };
            Some(Ty::Owner(*c, brand, ts))
        }
        _ => {
            let b = b.rebind_to(a);
            if !a.same_head(&b) {
                return None;
            }
            let written = written || a.writes_through();
            let args: Option<Vec<Ty>> = (a.args().zip(b.args()))
                .map(|((p, x), (_, y))| bound(v.then(p.variance()), x, y, written))
                .collect();
            Some(a.with_args(args?))
        }
    }
}

impl<'p> Checker<'p> {
    /// A checker over `idx`'s program that has checked nothing yet, recording into `probe` and
    /// abandoned when `cancel` becomes true (`poll_cancel`).
    fn new(
        idx: Index<'p>,
        probe: Option<Box<probe::Probe<'p>>>,
        cancel: Option<&'p AtomicBool>,
    ) -> Self {
        let live = Arc::new(Liveness::new(idx.program()));
        Checker::with_live(idx, live, probe, cancel)
    }

    /// `new`, with the program's liveness facts.
    fn with_live(
        idx: Index<'p>,
        live: Arc<Liveness>,
        probe: Option<Box<probe::Probe<'p>>>,
        cancel: Option<&'p AtomicBool>,
    ) -> Self {
        let prog = idx.program();
        let const_graph = (!prog.consts.is_empty()
            || !prog.const_refs.is_empty()
            || (prog.fns.iter()).any(|f| f.evaluable == Evaluable::Declared))
        .then(|| ConstGraph::sharing(prog, idx.canon_table()));
        Checker {
            const_graph,
            ..Checker::instances(idx, live, probe, cancel)
        }
    }

    /// A checker of body instances alone (`check_instance`), as a check's worker threads run
    /// (`units::workers`): no `const` graph, which only the declarations' check and the
    /// driver read.
    fn instances(
        idx: Index<'p>,
        live: Arc<Liveness>,
        probe: Option<Box<probe::Probe<'p>>>,
        cancel: Option<&'p AtomicBool>,
    ) -> Self {
        Checker {
            const_graph: None,
            idx,
            live,
            diags: Vec::new(),
            residual: BTreeSet::new(),
            ground_sites: HashSet::new(),
            literals: Literals::default(),
            seen: FxMap::default(),
            loan_reports: FxMap::default(),
            run_at: None,
            mute: 0,
            moving_home: None,
            under: Vec::new(),
            site_owns: None,
            answer_hint: None,
            view: View::default(),
            region_names: HashMap::new(),
            next_uid: 0,
            supplied: HashSet::new(),
            abort_tys: Vec::new(),
            handed: Vec::new(),
            probe,
            at: None,
            trial: None,
            unit: None,
            token_holds: None,
            frame_holds: None,
            abort_holds: None,
            beside_tasks: BesideTasks::new(),
            glue_stores: BTreeSet::new(),
            cb_abort_holds: None,
            checking: None,
            ways: HashMap::new(),
            scope: UnitScope::default(),
            reflect: reflect::ReflectScope::default(),
            loop_frames: Vec::new(),
            loop_runs: HashMap::new(),
            loop_passes: 0,
            closure_bodies: HashMap::new(),
            conds: HashSet::new(),
            lead_tests: HashMap::new(),
            cancel,
            declared: std::cell::RefCell::default(),
            held_lits: Vec::new(),
            held_spots: Vec::new(),
            closure_captures: HashSet::new(),
            receivers: HashMap::new(),
            replacing: None,
            group_spots: HashSet::new(),
            glue_checked: crate::fxhash::FxSet::default(),
            ty_answers: std::cell::RefCell::default(),
            viewed: RefCell::default(),
            wf_memo: WfMemo::default(),
            wf_marks: std::cell::Cell::new(0),
            drop_walk: None,
            #[cfg(debug_assertions)]
            quiet_reads: None,
        }
    }

    /// Abandons the check when its watch's cancel is true: the run unwinds with `Cancelled` to
    /// `Driver::check_program_cancellable`, so no long instance check or declaration check
    /// outlives a cancel by more than one expression or written type. The unwind runs no panic
    /// hook and touches nothing outside the run.
    fn poll_cancel(&self) {
        if self.cancel.is_some_and(|c| c.load(Ordering::Relaxed)) {
            std::panic::resume_unwind(Box::new(Cancelled));
        }
    }

    #[track_caller]
    fn err(&mut self, rule: Rule, span: Span, msg: impl Into<String>) {
        self.err_noted(rule, span, msg, Vec::new());
    }

    /// A diagnostic with secondary locations; the instance context follows them.
    #[track_caller]
    fn err_noted(&mut self, rule: Rule, span: Span, msg: impl Into<String>, notes: Vec<Note>) {
        self.err_blamed(rule, span, msg, notes, Blame::new());
    }

    /// A W-FnValue or R-Escape a boxed closure fixes: `site` is the written `fn` type to give
    /// a `dyn` type instead (`Diag::dyn_site`).
    #[track_caller]
    fn err_dyn(&mut self, rule: Rule, span: Span, msg: impl Into<String>, site: Option<Span>) {
        if let Some(i) = self.err_blamed(rule, span, msg, Vec::new(), Blame::new()) {
            let d = &mut self.diags[i];
            d.dyn_site = d.dyn_site.or(site);
        }
    }

    /// A diagnostic a `requires` on the function it is in removes (`Diag::fact_decl`).
    #[track_caller]
    fn err_declare_fact(&mut self, rule: Rule, span: Span, msg: String, decl: FactDecl) {
        if let Some(i) = self.err_blamed(rule, span, msg, Vec::new(), Blame::new()) {
            self.diags[i].fact_decl = Some(Box::new(decl));
        }
    }

    /// A diagnostic whose message names `rewrite` in the author's text (`Diag::rewrite`).
    #[track_caller]
    fn err_rewrite(&mut self, rule: Rule, span: Span, msg: String, rewrite: Rewrite) {
        self.err_helped(rule, span, msg, Some(rewrite));
    }

    /// The same, where there may be no rewrite to name.
    #[track_caller]
    fn err_helped(&mut self, rule: Rule, span: Span, msg: String, rewrite: Option<Rewrite>) {
        if let Some(i) = self.err_blamed(rule, span, msg, Vec::new(), Blame::new()) {
            self.diags[i].rewrite = rewrite.map(Box::new);
        }
    }

    /// A diagnostic that type parameter `owned`'s missing `owned` bound causes: `msg` says what
    /// was refused, and the diagnostic words the cause after it, with the edit (`Diag::owned`).
    /// A failure reported again in a diagnostic already made keeps its cause only where both
    /// have it (`Diag::merge_owned`). Returns the index of the diagnostic it is reported in, if
    /// reported.
    #[track_caller]
    fn err_owned(
        &mut self,
        (rule, span): (Rule, Span),
        msg: String,
        (notes, blame): (Vec<Note>, Blame),
        owned: Option<(String, Span)>,
    ) -> Option<usize> {
        let made = self.diags.len();
        let i = self.err_blamed(rule, span, msg, notes, blame)?;
        if i != made {
            self.diags[i].merge_owned(owned.as_ref());
            return Some(i);
        }
        self.diags[i].owned = owned.map(|(name, decl)| {
            let tp = tp_lookup(self.scope.tparams.tps(), &name);
            let copy = tp.is_some_and(|tp| tp.bound.copy);
            Box::new(OwnedBound { name, decl, copy })
        });
        Some(i)
    }

    /// A diagnostic whose surface reading `surface` says more than `msg` does (`Diag::surface`).
    #[track_caller]
    fn err_surface(&mut self, rule: Rule, span: Span, msg: String, surface: Option<String>) {
        if let Some(i) = self.err_blamed(rule, span, msg, Vec::new(), Blame::new()) {
            self.diags[i].surface = surface;
        }
    }

    /// R-Canon that comes down to `root`, a trait and the arguments nothing declares it at, when
    /// it does (`Diag::lacks`, `Diag::missing_impl`).
    #[track_caller]
    fn err_lacking(
        &mut self,
        span: Span,
        msg: String,
        surface: Option<String>,
        root: Option<reflect::Root<'_>>,
        served: &str,
    ) {
        let missing = root.and_then(|r| self.missing_impl(r, span, served));
        let lacks = root.map(|(e, args, n)| Box::new((e.to_string(), args.to_vec(), n)));
        if let Some(i) = self.err_blamed(Rule::Canon, span, msg, Vec::new(), Blame::new()) {
            let d = &mut self.diags[i];
            (d.surface, d.missing_impl, d.lacks) = (surface, missing, lacks);
        }
    }

    /// A failure that needs the capability facts `blame` (R-Bound): where inference may
    /// narrow a bound to remove one of them, the failure becomes a constraint instead. Returns
    /// the index of the diagnostic it is reported in, if reported.
    #[track_caller]
    fn err_blamed(
        &mut self,
        rule: Rule,
        span: Span,
        msg: impl Into<String>,
        notes: Vec<Note>,
        mut blame: Blame,
    ) -> Option<usize> {
        self.wf_marks.set(self.wf_marks.get() + 1);
        if let Some(n) = &mut self.trial {
            *n += 1;
            return None;
        }
        if self.mute > 0 {
            return None;
        }
        blame.extend(self.under.iter().cloned());
        let msg = msg.into();
        let i = self.diags.len();
        let first = *self.seen.entry((rule, span, msg.clone())).or_insert(i);
        if first != i {
            self.diags[first].blame.push(blame);
            return Some(first);
        }
        self.diags.push(Diag {
            notes,
            blame: vec![blame],
            ..Diag::new(rule, span, msg)
        });
        if self.probe.is_some() {
            self.probe_diag(std::panic::Location::caller());
        }
        Some(i)
    }

    /// Runs `f` as code that runs only while `fact` holds: each failure it reports also
    /// needs `fact`, so inference may narrow it away instead.
    fn under<T>(&mut self, fact: Fact, f: impl FnOnce(&mut Self) -> T) -> T {
        self.under.push(fact);
        let r = f(self);
        self.under.pop();
        r
    }

    /// Runs `f` as a trial: what it would report is counted, not reported. Returns its result
    /// and whether it found a failure; a trial inside it is its own.
    fn trial<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (T, bool) {
        let outer = self.trial.replace(0);
        let r = f(self);
        let found = std::mem::replace(&mut self.trial, outer).is_some_and(|n| n > 0);
        (r, found)
    }

    /// Records the constraints `why` as the causal chain of diagnostic `d` (R-Bound), unless it
    /// was reported before with its own.
    fn chain<'c>(&mut self, d: Option<usize>, why: impl IntoIterator<Item = &'c Constraint>) {
        if let Some(d) = d.and_then(|i| self.diags.get_mut(i))
            && d.chain.is_empty()
        {
            let why: Vec<&Constraint> = why.into_iter().collect();
            d.chain = why.iter().map(|c| c.link()).collect();
            if d.relocate.is_none() {
                d.relocate = why.iter().find_map(|c| c.relocate.clone());
            }
        }
    }

    fn uid(&mut self) -> usize {
        self.next_uid += 1;
        self.next_uid
    }

    fn expect_ty(&mut self, want: &Ty, got: &Ty, span: Span) {
        if !admits(want, got) {
            self.answer_meets(want, got, span);
            let hint = if admits(want, &got.dyn_unmarked()) {
                format!("; {DYN_MARKED_FOR_OWNED}")
            } else if admits(&want.dyn_unmarked(), &got.dyn_unmarked()) {
                format!("; {DYN_OWNED_FOR_MARKED}")
            } else {
                String::new()
            };
            let msg = format!("expected `{want}`, found `{got}`{hint}");
            // A borrow of an array where a view of its elements would do: no array unsizes, its
            // view is written (R-Array *Views*, decision 14974).
            let view = match got {
                Ty::Borrow(gm, a, _) => viewed_as(want, *gm, a).map(|m| Rewrite::View {
                    at: span,
                    to_mut: m.is_mut(),
                    from_mut: gm.is_mut(),
                }),
                _ => None,
            };
            match got {
                // An `&mut T` where `&T` would do: reborrowed shared, it is one.
                Ty::Borrow(Mutability::Mut, t, o)
                    if admits(want, &Ty::Borrow(Mutability::Shared, t.clone(), o.clone())) =>
                {
                    self.err_rewrite(Rule::Type, span, msg, Rewrite::Reborrow(span))
                }
                _ => match view {
                    Some(rewrite) => self.err_rewrite(Rule::Type, span, msg, rewrite),
                    None => self.err(Rule::Type, span, msg),
                },
            }
        }
    }

    /// `got` stands for `want` as argument `at` of a larger type: a clause's parameter for its
    /// op's, a callback's parameter for the one a built-in passes.
    fn expect_at(&mut self, at: Position, want: &Ty, got: &Ty, span: Span) {
        let v = at.variance();
        if !admits_at(v, want, got) {
            let msg = match v {
                Variance::Co => format!("expected `{want}`, found `{got}`"),
                Variance::Contra => format!("expected a type admitting `{want}`, found `{got}`"),
                Variance::Inv => format!("expected exactly `{want}`, found `{got}`"),
            };
            self.err(Rule::Type, span, msg);
        }
    }

    /// In `clause_with_ty`'s probe, the abstract answer `R` used as concrete type `t` fixes
    /// the answer type to `t`.
    fn answer_meets(&mut self, a: &Ty, b: &Ty, span: Span) {
        let Some(hint @ None) = &mut self.answer_hint else {
            return;
        };
        if let (Ty::Answer(_), t) | (t, Ty::Answer(_)) = (a, b)
            && !matches!(t, Ty::NewQueue | Ty::NewSlots)
            && fixes_answer(t)
        {
            *hint = Some((t.clone(), span));
        }
    }

    pub(super) fn destr(&self, ty: &Ty) -> Destr {
        self.idx.destr_with(ty, self.scope.tparams.tps())
    }
    /// `ask` of `ty` under the type parameters in scope, kept by type: the queries below walk
    /// the type's declarations, and a point asks them of every local live there. A type with
    /// no arguments other than a named one costs no walk and is not kept.
    fn type_answer(
        &self,
        q: TyQuery,
        ty: &Ty,
        ask: impl FnOnce(&Index<'p>, TParams) -> bool,
    ) -> bool {
        let tps = self.scope.tparams.tps();
        if !matches!(ty, Ty::Named(..)) && ty.args().next().is_none() {
            return ask(&self.idx, tps);
        }
        let (known, value) = q.bits();
        {
            let mut memo = self.ty_answers.borrow_mut();
            if memo.stamp != self.scope.tparams.stamp {
                memo.stamp = self.scope.tparams.stamp;
                memo.answers.clear();
            }
            if let Some(&bits) = memo.answers.get(ty)
                && bits & known != 0
            {
                return bits & value != 0;
            }
        }
        let answer = ask(&self.idx, tps);
        let bits = known | if answer { value } else { 0 };
        let mut memo = self.ty_answers.borrow_mut();
        match memo.answers.get_mut(ty) {
            Some(b) => *b |= bits,
            None => {
                memo.answers.insert(ty.clone(), bits);
            }
        }
        answer
    }
    pub(super) fn is_linear(&self, ty: &Ty) -> bool {
        self.type_answer(TyQuery::Linear, ty, |i, tps| i.is_linear_with(ty, tps))
    }
    pub(super) fn needs_drop(&self, ty: &Ty) -> bool {
        self.type_answer(TyQuery::NeedsDrop, ty, |i, tps| i.needs_drop_with(ty, tps))
    }
    pub(super) fn must_destroy(&self, ty: &Ty) -> bool {
        self.type_answer(TyQuery::MustDestroy, ty, |i, tps| {
            i.must_destroy_with(ty, tps)
        })
    }
    pub(super) fn discard_loses(&self, ty: &Ty) -> Owns {
        self.idx.discard_loses(ty, self.scope.tparams.tps())
    }
    pub(super) fn owns_cont(&self, ty: &Ty) -> bool {
        self.idx.owns_cont(ty, self.scope.tparams.tps())
    }
    pub(super) fn is_copy(&self, ty: &Ty) -> bool {
        self.type_answer(TyQuery::Copy, ty, |i, tps| i.is_copy_with(ty, tps))
    }
    pub(super) fn is_fix(&self, ty: &Ty) -> bool {
        self.type_answer(TyQuery::Fix, ty, |i, tps| i.is_fix_with(ty, tps))
    }
    pub(super) fn portable(&self, ty: &Ty) -> bool {
        self.type_answer(TyQuery::Portable, ty, |i, tps| i.portable_with(ty, tps))
    }
    /// `Index::carries_borrow` of a type this code names (a local's, a place's): its `owned`
    /// type parameters hold no borrow. A callee's or an op's declared type keeps every
    /// parameter borrowing (`self.idx.carries_borrow`): its names are not this code's.
    pub(super) fn carries_borrow(&self, ty: &Ty) -> bool {
        self.type_answer(TyQuery::CarriesBorrow, ty, |i, tps| {
            i.carries_borrow_with(ty, tps)
        })
    }
    pub(super) fn has_mut_borrow(&self, ty: &Ty) -> bool {
        self.type_answer(TyQuery::HasMutBorrow, ty, |i, tps| {
            i.has_mut_borrow_with(ty, tps)
        })
    }
    /// `type_answer` of local `l`'s type, kept in `l` (`LocalInfo::answers`) under the type
    /// parameters in scope: a point asks these of every local live there.
    fn local_answer(
        &self,
        l: &LocalInfo,
        q: TyQuery,
        ask: impl FnOnce(&Index<'p>, &Ty, TParams) -> bool,
    ) -> bool {
        let (stamp, bits) = (self.scope.tparams.stamp, q.bits());
        l.answer(stamp, bits, |ty| {
            self.type_answer(q, ty, |i, tps| ask(i, ty, tps))
        })
    }
    /// `is_linear` of local `l`'s type, kept in `l`.
    pub(super) fn local_is_linear(&self, l: &LocalInfo) -> bool {
        self.local_answer(l, TyQuery::Linear, |i, ty, tps| i.is_linear_with(ty, tps))
    }
    /// `must_destroy` of local `l`'s type, kept in `l`.
    pub(super) fn local_must_destroy(&self, l: &LocalInfo) -> bool {
        self.local_answer(l, TyQuery::MustDestroy, |i, ty, tps| {
            i.must_destroy_with(ty, tps)
        })
    }
    /// `is_copy` of local `l`'s type, kept in `l`.
    pub(super) fn local_is_copy(&self, l: &LocalInfo) -> bool {
        self.local_answer(l, TyQuery::Copy, |i, ty, tps| i.is_copy_with(ty, tps))
    }
    /// `has_mut_borrow` of local `l`'s type, kept in `l`.
    pub(super) fn local_has_mut_borrow(&self, l: &LocalInfo) -> bool {
        self.local_answer(l, TyQuery::HasMutBorrow, |i, ty, tps| {
            i.has_mut_borrow_with(ty, tps)
        })
    }
    /// `releases` of local `l`'s type, kept in `l`, or of what its `move(…)` list moved into the
    /// task literal it holds, dropped with a literal that never becomes a task.
    pub(super) fn local_releases(&self, l: &LocalInfo) -> bool {
        self.local_answer(l, TyQuery::Releases, |i, ty, tps| {
            i.drop_releases(ty) && !i.must_destroy_with(ty, tps)
        }) || (l.closure.as_ref()).is_some_and(|c| c.moved.iter().any(|(_, t)| self.releases(t)))
    }
    /// Whether a value of `ty` reaches an `&mut` on no shared-reached path
    /// (`Index::exclusive_mut_with`): a copy of it is a writer (W-Type clause 15).
    pub(super) fn exclusive_mut(&self, ty: &Ty) -> bool {
        self.idx.exclusive_mut_with(ty, self.scope.tparams.tps())
    }
    /// The regions whose storage a value of `ty` may reach through handles, the storage behind
    /// this code's type parameters included (`Index::storage_regions`, R-Spawn clause 12).
    pub(super) fn storage_regions(&self, ty: &Ty, out: &mut BTreeSet<Storage>) {
        self.idx.storage_regions(ty, self.scope.tparams.tps(), out);
    }
    /// The regions whose storage a value of `ty` reaches through the `Ref` and `Gen` handles it
    /// holds by value, which each of its copies reaches alike (R-Spawn clause 12); none for a
    /// borrow, whose referent is what it reaches.
    pub(super) fn value_handles(&self, ty: &Ty) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        if !matches!(ty, Ty::Borrow(..)) {
            self.idx.value_handles(ty, &mut out);
        }
        out
    }
    /// What `T: copy` excludes (R-TypeBound clause 8): the writer through which copies of a
    /// value of `ty` would write the same storage, an `&mut` or a region handle
    /// (`Index::copies_share_writer`).
    fn copies_write(&self, ty: &Ty) -> Option<&'static str> {
        if self.has_mut_borrow(ty) {
            return Some("an `&mut`");
        }
        self.idx
            .copies_share_writer(ty)
            .then_some("a region handle")
    }

    /// W-Type: a `Layout` is held whole by a parameter, local or operand, never stored (a
    /// field, payload or handler field `what`, a type argument or a pointee): so a clause holds
    /// only the request it is handed, and forwards it or aborts (decision 653).
    pub(super) fn layout_not_stored(&mut self, ty: &Ty, span: Span, what: &str) -> bool {
        if !Index::is_layout(ty) {
            return true;
        }
        let msg = format!(
            "{what} holds a `Layout`, the request an allocator is handed: it is passed on whole, never stored"
        );
        self.err(Rule::Type, span, msg);
        false
    }

    /// R-Canon clause 11 × R-TypeBound clause 6: code with a pool of its own (`pool`: a callee's
    /// or handler's `drops` bound, drop glue's capabilities, a canonical
    /// handler's resolved here) destroys what values of drop row `dr` hold of this unit's type
    /// parameters. One with an undeclared `drops` bound is destroyed with what that pool holds
    /// of this unit's capabilities alone, so its entry in `ctx.destroy_pools` keeps only those
    /// (`flow::meet_pools`): where a canonical declaration or installation fixes it, the
    /// trait row is met with them.
    pub(super) fn note_pool(&self, ctx: &Ctx, dr: &droprow::DropRow<'_>, pool: &[CapInfo]) {
        let tps = self.scope.tparams.tps();
        let undeclared: Vec<&String> = (dr.params.iter())
            .filter(|p| tp_lookup(tps, p).is_some_and(|tp| tp.bound.drops.is_none()))
            .collect();
        if undeclared.is_empty() {
            return;
        }
        // Each capability of this unit the pool holds: itself, or for a `Free`, one serving its
        // region. An `Alloc` the pool holds only as its `Free` (a `drops` bound's, `drops_supply`,
        // or a `Free` serving its region) is entered as that (`held_as_free`): glue may take the
        // `Alloc` itself (`drop[a: Alloc]`), which such a pool would not supply. A held `Alloc`
        // is entered under both, so a meet keeps its `Free` where another pool gives only that.
        let mut held = BTreeSet::new();
        for p in self.scope.caps.iter() {
            let Some(c) = ctx.drops_bound_cap(&p.name) else {
                continue;
            };
            let itself = (pool.iter()).any(|q| q.uid == c.uid && q.sig.role == c.sig.role);
            if itself || c.sig.role == Role::Free && pool_holds(pool, c) {
                held.insert(p.name.clone());
            }
            if c.sig.role == Role::Alloc && pool_holds(pool, c) {
                held.insert(held_as_free(&p.name));
            }
        }
        let more = undeclared
            .into_iter()
            .map(|p| (p.clone(), held.clone()))
            .collect();
        meet_pools(&mut ctx.destroy_pools.borrow_mut(), more);
    }

    /// What capability `c`, supplied for a `drops` bound, gives the destruction of an instance
    /// (R-DropRow clause 14, R-TypeBound clause 7): an `Alloc` only its `Free` (W-Cap clause 10),
    /// since storage holding the instance may reclaim it with `free` alone (`Buf`'s glue, R-TypeBound
    /// clause 10), so glue taking the `Alloc` itself (`drop[a: Alloc]`) finds none; any other
    /// capability, itself.
    pub(super) fn drops_supply(&self, c: &CapInfo) -> CapInfo {
        if c.sig.role != Role::Alloc {
            return c.clone();
        }
        let mut v = self.view_as(c, Role::Free.effect());
        let sig = std::rc::Rc::make_mut(&mut v.sig);
        sig.effect = Role::Free.effect().into();
        sig.role = Role::Free;
        v
    }

    /// Records the type parameters of this unit a destruction with drop row `dr` destroys, so
    /// its callers check their instances (R-TypeBound clauses 9–10). `raw`: the values are
    /// written into raw storage in that region, which reclaims them by its `free` alone: only
    /// an undeclared parameter is recorded then (a declared one's bound is the author's).
    pub(super) fn note_destroyed(
        &self,
        ctx: &mut Ctx,
        dr: &droprow::DropRow<'_>,
        raw: Option<&str>,
    ) {
        for p in &dr.params {
            match raw {
                None => {
                    ctx.destroyed_tparams.insert(p.clone());
                }
                Some(r) => {
                    let undeclared = tp_lookup(self.scope.tparams.tps(), p)
                        .is_some_and(|tp| tp.bound.drops.is_none());
                    if undeclared {
                        (ctx.stored_tparams.entry(p.clone()).or_default()).insert(r.to_string());
                    }
                }
            }
        }
    }

    /// The effect instance capability parameter `p` names, `sub` substituted for the unit's
    /// type parameters.
    pub(super) fn cap_param_args(&self, p: &CapParam, sub: &[(String, Ty)]) -> Vec<Ty> {
        let args = p.effect_args.iter().map(|(t, _)| t.subst_ty(sub)).collect();
        self.effect_args(&p.effect, args)
    }

    /// `args` with the defaults of effect `name`'s trailing type parameters filled.
    pub(super) fn effect_args(&self, name: &str, mut args: Vec<Ty>) -> Vec<Ty> {
        if let Some(e) = self.idx.effect_decl(name) {
            fill_type_defaults(&e.tparams, &mut args);
        }
        args
    }
    pub(super) fn ambient_reg(&self) -> &'static str {
        self.scope.root.unwrap_or(AMBIENT)
    }

    fn effect_sig(&self, effect: &str, args: Vec<Ty>) -> CapSig {
        let role = self.idx.role(effect);
        let kinds = (self.idx.effect_decl(effect))
            .map(|e| e.ops.iter().map(|o| (o.name.clone(), o.kind)).collect())
            .unwrap_or_default();
        CapSig {
            exposure: self.op_exposure(effect, &args),
            effect: effect.into(),
            args,
            role,
            kinds,
            row: BTreeSet::new(),
            attrs: HandlerAttrs::default(),
            region: None,
            portable_state: true,
            stateless: false,
            inst_shared: true,
            writes_state: false,
            writes_behind: false,
            pins_resume: false,
            migrates: false,
            op_migration: None,
            sched: false,
            loan_sched: false,
        }
    }

    /// What `effect`'s op signatures at the instance `args` expose of a handler's clauses
    /// (`OpExposure`). An argument type naming a type parameter may borrow (R-TypeBound clause
    /// 3), so an instance not yet known lends through every op that takes one.
    pub(super) fn op_exposure(&self, effect: &str, args: &[Ty]) -> OpExposure {
        let Some(e) = self.idx.effect_decl(effect) else {
            return OpExposure {
                lends: BTreeSet::new(),
                dispatches: false,
            };
        };
        let sub = subst_for(&e.tparams, args);
        let lends_by = |t: &Ty| {
            let t = t.subst_ty(&sub);
            let mut rs = Vec::new();
            t.regions(&mut rs);
            !rs.is_empty() || self.idx.carries_borrow(&t)
        };
        OpExposure {
            lends: (e.ops.iter())
                .filter(|o| o.params.iter().any(|p| lends_by(&p.ty)))
                .map(|o| o.name.clone())
                .collect(),
            dispatches: e.ops.iter().any(|o| o.params.iter().any(|p| p.held)),
        }
    }

    /// Capability `c` used as one of `effect`, which its own includes (an `Alloc` used as the
    /// `Free` of its region, design decision 52): only `effect`'s ops are entered through it, so
    /// its edges are theirs, not those of the ops it adds (`alloc`'s A edge).
    pub(super) fn view_as(&self, c: &CapInfo, effect: &str) -> CapInfo {
        let mut v = c.clone();
        if c.sig.effect != effect && self.idx.effect_decl(effect).is_some() {
            let mut viewed = self.viewed.borrow_mut();
            let views = viewed.entry(Rc::as_ptr(&c.sig).addr()).or_default();
            v.sig = match views.iter().find(|(e, ..)| **e == *effect) {
                Some((_, _, view)) => Rc::clone(view),
                None => {
                    let mut sig = (*c.sig).clone();
                    sig.kinds.retain(|op, _| self.idx.op(effect, op).is_some());
                    let view = Rc::new(sig);
                    views.push((effect.into(), Rc::clone(&c.sig), Rc::clone(&view)));
                    view
                }
            };
        }
        v
    }

    /// Op `op` of effect `effect` at the instance `args`.
    pub(super) fn op_subst(&self, effect: &str, args: &[Ty], op: &str) -> Option<OpDecl> {
        let e = self.idx.effect_decl(effect)?;
        let decl = self.idx.op(effect, op)?;
        // An origin names a parameter of the signature it is written in, not of this op: what
        // an instance's argument brings of one (`B = &{self[i]} u8`) says nothing here.
        let mut sub = subst_for(&e.tparams, args);
        for (_, t) in sub.iter_mut().filter(|(_, t)| t.names_origins()) {
            *t = t.without_origins();
        }
        let params = decl
            .params
            .iter()
            .map(|p| Param {
                ty: p.ty.subst_ty(&sub),
                ..p.clone()
            })
            .collect();
        Some(OpDecl {
            kind: decl.kind,
            name: decl.name.clone(),
            params,
            ret: decl.ret.subst_ty(&sub),
            ret_span: decl.ret_span,
            row: decl.row.clone(),
            terminates: decl.terminates,
            ensures: decl.ensures.clone(),
            span: decl.span,
        })
    }
    /// The check runs code at `edge`; a ghost check runs none.
    pub(super) fn visit(&mut self, edge: Edge) {
        if self.mute == 0
            && let Some(Probe::Sites(p)) = self.probe.as_deref_mut()
        {
            p.edges.push(edge);
        }
    }

    /// The summary of `unit` this check has already read (`published`), if it has: a reader
    /// that cannot record a read itself sees only what the check used.
    pub(super) fn summary_read(&self, unit: Unit<'p>) -> Option<Arc<InstSummary>> {
        if let Unit::Fn(n) = unit
            && let Some(s) = self.declared_summary(n)
        {
            return Some(s);
        }
        self.view.was_read(unit).cloned()
    }

    /// What performing `op` on capability `info` does by itself, at the kind `info` gives it
    /// (its declared kind without one): its atom, the effect declaring the op among those its
    /// effect includes (W-Cap clause 9; decision 5424), the op's edges there (a covering
    /// `shield` removes A), and entering the capability with that op's clause. A built-in that
    /// performs an op (`new`, `alloc_raw`, `free_raw`, `resize_raw`, a trapping site, an
    /// owner's backing) takes this, as a perform does. An owner's capability whose backing is
    /// not in view runs a backing nothing here knows: its `use_row` is charged here, outside
    /// every handler (R-Owner clause 7).
    pub(super) fn op_eff(&self, ctx: &Ctx, info: &CapInfo, op: &str) -> Eff {
        let declared =
            || (self.op_subst(&info.sig.effect, &info.sig.args, op)).map_or(Kind::Tail, |d| d.kind);
        let kind = info.sig.kinds.get(op).copied().unwrap_or_else(declared);
        let mut here = Eff::default();
        if info.level != OPAQUE {
            let atom = match crate::bound::Effects::declaring(&self.idx, &info.sig.effect, op) {
                Some(d) if d != info.sig.effect => Atom::named(d),
                _ => info.sig.atom(),
            };
            here.atoms.insert((atom, info.level));
        } else {
            here.atoms
                .extend(info.use_row.iter().map(|a| (a.clone(), OUTER)));
        }
        let ed = op_edges(kind, shields(ctx.shield, info.level));
        let raise = matches!(kind, Kind::Raise | Kind::Fallible);
        enter_cap(
            &mut here,
            info,
            (ed, raise),
            || info.kind_cause(op, ONLY_A),
            Some(op),
        );
        here
    }
}

impl Ctx {
    /// The capability of `ctx` that entry `name` of a `drops` bound on the type parameters in
    /// scope stands for: the code unit's (or drop glue's) capability parameter of that name.
    pub(super) fn drops_bound_cap<'c>(&'c self, name: &str) -> Option<&'c CapInfo> {
        match self.lookup(name) {
            Some(Binding::Cap(c)) => Some(c),
            _ => None,
        }
    }
}
