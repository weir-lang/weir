//! The binary form of a function's summary (`put_summary`, `get_summary`) and of a residual row's
//! atoms: every field of every type a function's `InstSummary` holds, its `why` and the types
//! its bounds and constraints name included, written as the value is, so reading it back gives
//! the value itself. An enum is a tag, then its fields; a tag no variant has is no value, and a
//! type nests no deeper than `Reader::nested` admits.

use super::*;

macro_rules! function {
    ($($field:ident),+ $(,)?) => {
        pub(super) fn put_summary(s: &InstSummary, w: &mut Writer) {
            let InstSummary { handler, $($field),+ } = s;
            assert!(handler.is_none(), "not a function summary");
            $($field.put(w);)+
        }

        pub(super) fn get_summary(r: &mut Reader<'_>) -> Option<InstSummary> {
            Some(InstSummary { handler: None, $($field: Wire::get(r)?),+ })
        }
    };
}

function!(
    callbacks,
    migrates,
    aborts,
    pauses,
    holds_params,
    enters_backings,
    borrows_caps,
    holds_caps,
    kept,
    cleanup_on,
    gets,
    puts,
    sched,
    holds_loans,
    holds_tokens,
    holds_frames,
    holds_aborts,
    beside_tasks,
    loans,
    bounds,
    why,
    writes,
    moves,
    gains,
    unstored,
    returned,
    within,
    destroys,
    stores,
    destroy_pools,
);

record!(CallbackSummary {
    env,
    given,
    pinned,
    holds,
    handed,
    handed_of,
    locked,
    aborts_held,
    tasks,
    task_local,
    cleanup_on,
    in_cleanup,
    quiet,
    given_puts,
});

record!(Edges { a, s });

record!(Loans { caps, calls });

record!(Hold { of, any_mode });

record!(Constraint {
    need,
    rule,
    span,
    msg,
    unguarded,
    admits,
    relocate,
    root,
});

record!(Unguarded { name, var, ty });

record!(Admits {
    function,
    param,
    default,
});

record!(Declare {
    before,
    param,
    after,
    applicable,
});

record!(BoundRoot {
    rule,
    span,
    msg,
    req,
    hops,
    admits,
});

record!(Note { span, msg, surface });

record!(CapSig {
    effect,
    args,
    role,
    kinds,
    row,
    attrs,
    region,
    portable_state,
    stateless,
    inst_shared,
    writes_state,
    writes_behind,
    pins_resume,
    migrates,
    op_migration,
    sched,
    loan_sched,
    exposure,
});

record!(OpMigration {
    holds_args,
    pins_args,
    aborts_args,
});

record!(OpExposure { lends, dispatches });

record!(HandlerAttrs {
    recv,
    policy,
    dispatch,
    fix,
    destr,
    region_from,
});

record!(AnswerKind {
    destr,
    copy,
    portable,
    quiet,
});

record!(FnTy {
    rparams,
    caps,
    params,
    ret,
    limit,
    portable,
});

record!(CapParam {
    name,
    effect,
    region,
    bound,
    span,
    binder,
    effect_args,
    reserve,
});

record!(BoundDecl {
    kinds,
    attrs,
    opt_in,
    row,
    inside,
    span,
});

record!(BoundExpr { terms });

record!(GroundSpec { except, atoms });

record!(OriginPath { path, range });

record!(FactTerm {
    path,
    offset,
    consts,
});

record!(FactConst { sign, name, value });

variants!(Kind {
    0 => Tail,
    1 => Fallible,
    2 => Raise,
    3 => Terminal,
    4 => Linear,
    5 => Once,
});

variants!(Destr {
    0 => Forget,
    1 => Destruct,
    2 => Linear,
});

variants!(BoundAttr {
    0 => Any,
    1 => Unpinned,
    2 => Shared,
    3 => Portable,
    4 => Local,
    5 => Quiet,
    6 => Terminates,
    7 => Movable,
    8 => Forget,
});

variants!(BoundOptIn {
    0 => Migrates,
    1 => Cross,
});

variants!(GroundAtom {
    0 => Heap,
    1 => Block,
    2 => Io,
    3 => Halt,
    4 => Thread,
    5 => Diverge,
    6 => Foreign,
});

variants!(Recv {
    0 => Excl,
    1 => Shared,
});

variants!(Policy {
    0 => Any,
    1 => Strict,
});

variants!(Dispatch {
    0 => Same,
    1 => Cross,
});

variants!(Role {
    0 => Plain,
    1 => Alloc,
    2 => Free,
    3 => Lock,
});

variants!(RegionClass {
    0 => Arena,
    1 => Tracked,
    2 => Pool,
});

variants!(Count {
    0 => Plain,
    1 => Atomic,
});

variants!(DynHolds {
    0 => Owned,
    1 => Borrows,
});

variants!(Mutability {
    0 => Shared,
    1 => Mut,
});

variants!(IntTy {
    0 => I8,
    1 => I16,
    2 => I32,
    3 => I64,
    4 => Isize,
    5 => U8,
    6 => U16,
    7 => U32,
    8 => U64,
    9 => Usize,
});

variants!(FloatTy {
    0 => F32,
    1 => F64,
});

variants!(Sign {
    0 => Plus,
    1 => Minus,
});

/// By name: the binary names no rule by its place in `Rule::ALL`.
impl Wire for Rule {
    fn put(&self, w: &mut Writer) {
        w.str(self.name());
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        Rule::from_name(&r.str()?)
    }
}

/// The set's atoms, one bit each in `GroundAtom::ALL`'s order.
impl Wire for Ground {
    fn put(&self, w: &mut Writer) {
        let bits = (GroundAtom::ALL.iter().enumerate())
            .filter(|(_, a)| self.contains(**a))
            .fold(0u8, |bits, (i, _)| bits | 1 << i);
        bits.put(w);
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        let bits = u8::get(r)?;
        if bits >> GroundAtom::ALL.len() != 0 {
            return None;
        }
        Some(
            (GroundAtom::ALL.iter().enumerate())
                .filter(|(i, _)| bits & 1 << i != 0)
                .fold(Ground::NONE, |g, (_, a)| g.with(*a)),
        )
    }
}

impl Wire for TyName {
    fn put(&self, w: &mut Writer) {
        w.str(self.as_str());
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        Some(TyName::from(r.str()?))
    }
}

/// Its text and where its effect's name ends, read back only where `EffAtom::printed` finds the
/// same end.
impl Wire for EffAtom {
    fn put(&self, w: &mut Writer) {
        w.str(self.key());
        self.effect().len().put(w);
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        let key = r.str()?;
        let effect_len = usize::get(r)?;
        let a = EffAtom::printed(&key);
        (a.effect().len() == effect_len).then_some(a)
    }
}

variants!(Atom {
    0 => Rest { except, ground },
    1 => Ground(atom),
    2 => Named(name),
});

variants!(Cause {
    0 => Cap(index, need),
    1 => Moves(index, via),
    2 => Iface(step),
    3 => Fixed,
});

variants!(Narrowing {
    0 => Kind(op, kind),
    1 => Attr(attr),
    2 => Row(row),
    3 => Inside(inside),
});

variants!(Via {
    0 => Resume,
    1 => HoldsArgs(op),
    2 => PinsArgs(op),
    3 => AbortsArgs(op),
});

variants!(IfaceStep {
    0 => ResumeWithout(edges),
    1 => ResumeNoMigrate,
    2 => ResumePinned,
    3 => ResumeTerminates,
    4 => AnswerDestruct,
    5 => AnswerForget,
    6 => AnswerCopy,
    7 => AnswerPortable,
    8 => AnswerQuiet,
});

variants!(Inside { 0 => Name(name), 1 => Captures });
variants!(Storage { 0 => Region(region), 1 => Allocator(allocator), 2 => Param(param) });
variants!(Taker { 0 => Cap(cap, op), 1 => Callback(callback) });
variants!(LoanSite { 0 => Callback(callback), 1 => Backing(backing) });
variants!(PutBy { 0 => Own(storage), 1 => Cap(cap), 2 => Callback(callback), 3 => Backing });
variants!(Entered { 0 => Cap(cap), 1 => Callback(callback) });

variants!(LoanOf { 0 => Lent, 1 => Receiver, 2 => Reach });

impl Wire for CapBound {
    fn put(&self, w: &mut Writer) {
        let CapBound(sig, inside) = self;
        sig.put(w);
        inside.put(w);
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        Some(CapBound(Wire::get(r)?, Wire::get(r)?))
    }
}

variants!(Need { 0 => Cap(index, need), 1 => Iface(step) });
variants!(Footprint { 0 => All, 1 => Paths(paths) });
variants!(Step {
    0 => Field(name),
    1 => Deref,
    2 => Payload(variant, index),
    3 => Len,
    4 => Elems,
    5 => Slot(index, param),
    6 => Any,
});

variants!(BoundRowAtom { 0 => Name(name), 1 => Rest { except, ground } });
variants!(BoundTerm { 0 => Named(name), 1 => Parts { names, ground, edges } });
variants!(BoundNames { 0 => Any, 1 => Only(names), 2 => Except(names) });
variants!(Len { 0 => Lit(n), 1 => Const(name, value) });
variants!(Lane { 0 => Int(ty), 1 => Float(ty) });

// Capability arguments can themselves be function types with capability arguments.
variants!(Ty nested {
    0 => Unit,
    1 => Int,
    2 => Bool,
    3 => Char,
    4 => Str,
    5 => Never,
    6 => Error,
    7 => Named(name, home, args),
    8 => Boxed(region, ty),
    9 => Borrow(mutable, ty, origins),
    10 => RRef(region, ty),
    11 => Ptr(region, ty),
    12 => Mem(region),
    13 => Slice(ty),
    14 => Gen(region, ty),
    15 => Rc(count, region, ty),
    16 => Cont(ty, kind),
    17 => Queue(ty, kind),
    18 => NewQueue,
    19 => Waker,
    20 => Fd,
    21 => Group,
    22 => Atomic(ty),
    23 => Mutex(ty),
    24 => Slots(ty, kind),
    25 => NewSlots,
    26 => Answer(kind),
    27 => Owner(class, brand, releases),
    28 => Fn(sig),
    29 => Dyn(region, mutable, holds, sig),
    30 => Param(name),
    31 => Fixed(ty),
    32 => Float(ty),
    33 => Simd(n, lane),
    34 => Mask(n, lane),
    35 => Array(n, ty),
});
