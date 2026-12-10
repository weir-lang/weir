//! Random Core W programs built only from constructs inside the kernel model's fragment
//! (`weir kernel`, model/KW/Syntax.lean): user effects of every control kind, handlers with
//! `mut` and borrowing fields, Δ_inst capabilities, `shared` receivers, queues of
//! continuations, `finally`, structs with glue, a struct with fields as data (S6 R2), enums
//! matched by value and by borrow, `&` borrows of locals and handler state, guards, functions
//! with capability and borrow parameters, and the prelude's `Alloc` and `Free` as capabilities
//! only, the frame `Alloc` of a clause resuming outside its tail (R-FrameAlloc; roadmap "Next"
//! 10.7, S6 R1), field places (S6 R3): reads, borrows, writes and `match`es of `x.f`, through
//! a borrow (`b.f`, `(*b).f`), projections of a temporary, and glue reading and consuming
//! `self.f`, and `&mut` (decision 2460): `&mut Int` parameters of functions and ops, `&mut x`,
//! reborrows `&mut *r` and `&*r`, writes `*r = v`, reads `*r`, functions returning a borrow of
//! an `&mut` parameter, and `match &mut x` with `&mut` payload binders, and generic `fn`s
//! (decision 2760): type parameters bounded by a destruction kind, `copy`, `portable` and
//! `drops {…}` naming the `fn`'s capabilities (two of one effect now and then, decision 1490),
//! values of them, `&U` and `&mut U` parameters, a `U` result, bodies consuming them by
//! `destroy` (pools in several orders, `[]`, or inside a `with` of the bound capability's
//! effect), `destroy[…]`, `forget`, `discard`, `let y: U = x;`, `*r = x`, `if` branches and
//! calls `f<τ̄>[…](…)` forwarding them, and instantiations from every unit at `Int`, `Bool`,
//! `Str`, `Unit`, `&Int`, `&mut Int`, the program's enum and structs and the caller's own
//! type parameter, mostly meeting the bounds, now and then not (R-TypeBound, R-DropRow). S6 R5:
//! arena owners `arena[c]()`, activations `with o { … }`, region capabilities `o.alloc` and
//! `o.free` for `new`, calls (instantiating a callee's `_` at the region), `with` and
//! `destroy`, `alloc_ref`/`leak_ref`, reads and writes through `Ref[o] T`, `Box[o] T` and
//! `Ref[_] T` parameters, and releases (scope end, `destroy o`, overwrite, moves); S6 R6a:
//! tracked arenas and pools in a block of their own (`released_owner`), `alloc_ref` into one,
//! `gen_*` and `*[pa] g` through a `Panic` in scope, and their release by `destroy`. S6 R7: user
//! `Alloc` and `Free` handlers with `region up` (in a program with boxes and no owner) whose
//! clauses `event`, abort or take nothing back, and `with`s of them, nested now and then, around
//! boxes allocated and reclaimed through them (`declare_allocs`, `alloc_stmt`). Scheduling
//! points (decision 3600): a struct `D` whose capability-free glue installs a handler and
//! suspends on it, or installs one whose clause reaches no scheduling point, as the body value
//! of a `with` whose clause destroys its answer (R1); a `pub fn` with a `quiet` capability
//! parameter, supplied, directly or through a caller that inference narrows, instances whose
//! `tail` clause installs a handler and suspends on it, whose `tail` clause or `finally`
//! resumes a queued continuation, or that are quiet (R4); a `shared` clause holding
//! `&mut self.f` across a point that installs a handler and suspends on it, or across one that
//! reaches no scheduling point (R3); a handler with no suspending clause whose clause
//! installs a handler and suspends on it or resumes a queued continuation, mostly the struct's
//! glue suspending on its effect, and generic calls handed its instance as a `drops` pool or
//! `destroy`s of a type parameter's value inside a `with` of it (R2, decision 2863). One program
//! in six is deref-only (decision 3522): its only `&mut` is `match &mut x` of an enum local
//! whose binders are only read `*b` and written `*b = v`, now and then of an `Int` or unbound
//! `x`, or with a binder used whole (`(*b).f`, under a shadowing `let`, moved, or an `Int`
//! argument); it has no generic function, so no scheduling handler, and no `shared` hold. S6
//! R6b (`home_stmt`): homed structs placed in an arena and stored into, a box in a struct's
//! field, and a `fn` with a region parameter and an `Alloc[heap]` returning a `Box[heap]`.
//! Decision 82's kernel (`kernel_handle_stmt`, decision 7720): an `&mut` held in a `Gen` node's
//! payload, a `Ref` target or a `shared` clause's state, written through, copied out or
//! `&mut`-borrowed (W-Type), or its accepted in-place twin, and its owned cells
//! (`kernel_owned_stmt`, decision 7750): `&mut` of a `shared` clause's state owning storage (a
//! glue struct, a box, a struct holding one; W-Type clause 21), or its accepted twin (an `Int`
//! field, a shared borrow, an exclusive receiver, `finally`, a linear struct), both drawn after
//! every other choice. Design decision 84's kernel (`kernel_state_lend_stmt`), drawn after
//! them: an op result `&*self.h` reborrowed through the state's `&mut Int` and used past the
//! `with` or past another op of the instance (R-Loan clause 23), or its accepted twin (the
//! result dropped first, or the state `&Int`).
//! `just model-gen-diff` runs `KW.check` against weir over them (`WEIR_GEN_FRAGMENT=1`); the
//! full generator's programs almost never stay inside the fragment. Every decision is drawn
//! from a [`Source`], as the full generator's.

use super::Source;

/// A value type of the fragment the generator writes. `Never` is only an op result.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum T {
    Unit,
    Int,
    Bool,
    Str,
    /// `&Int`.
    Ref,
    /// `&mut Int`: moved by a read; `*r` reads and writes and reborrows leave it.
    MutRef,
    /// The program's enum.
    Enum,
    /// The program's fieldless struct.
    Strukt,
    /// The program's struct with fields.
    Rec,
    /// Type parameter `.0` of the generic `fn` being written (`U0`, `U1`; `Gen::tps`).
    Param(u8),
    /// `&U.0`.
    ParamRef(u8),
    /// `&mut U.0`: moved by a read.
    ParamMut(u8),
    /// `Box[_] .0` (S6 R4), of `Rec`, `Strukt` or `Enum`: never `copy`, destroyed through a
    /// `Free` or `Alloc` in scope (`consume_box`).
    Boxed(&'static T),
    /// An arena owner (S6 R5) of region `.0` (`Gen::regions`), moved by a read; written
    /// `Arena` only in a `let` annotation.
    Owner(u16),
    /// `Box[o] .0` in region `.1`, `o` its owner's name: as `Boxed`, reclaimed by the owner.
    RBox(&'static T, u16),
    /// `Ref[o] .0` of region `.1` (`AMB`: `Ref[_]`, a `fn` parameter's): copied.
    RRef(&'static T, u16),
    Never,
}

/// The region of a `Ref[_]` parameter: the caller's, live for the whole body.
const AMB: u16 = u16::MAX;

/// A generic `fn`'s parameter type with its type arguments substituted: a value of the type,
/// or an `&` or `&mut` borrow of one.
#[derive(Clone, Copy)]
enum Arg {
    Val(T),
    Shr(T),
    Mut(T),
}

/// A type parameter's bounds (R-TypeBound clause 1): its destruction kind, if written,
/// `copy`, `portable`, and `drops {…}`, if written, as indices into the `fn`'s capabilities.
#[derive(Clone)]
struct Bound {
    destr: Option<&'static str>,
    copy: bool,
    portable: bool,
    drops: Option<Vec<usize>>,
}

impl Bound {
    /// The destruction kind it admits, as a rank: 0 `forget`, 1 `destruct`, 2 `linear`
    /// (`destruct` unwritten, `forget` when `copy`).
    fn rank(&self) -> usize {
        match self.destr {
            Some("forget") => 0,
            Some("linear") => 2,
            Some(_) => 1,
            None if self.copy => 0,
            None => 1,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Tail,
    Fallible,
    Raise,
    Terminal,
    Linear,
    Once,
}

impl Kind {
    fn word(self) -> &'static str {
        match self {
            Kind::Tail => "tail",
            Kind::Fallible => "fallible",
            Kind::Raise => "raise",
            Kind::Terminal => "terminal",
            Kind::Linear => "linear",
            Kind::Once => "once",
        }
    }

    /// The kinds a clause may implement an op of this kind at (stricter or equal).
    fn clause_kinds(self) -> &'static [Kind] {
        match self {
            Kind::Tail => &[Kind::Tail],
            Kind::Fallible => &[Kind::Fallible, Kind::Tail],
            Kind::Raise => &[Kind::Raise, Kind::Terminal],
            Kind::Terminal => &[Kind::Terminal],
            Kind::Linear => &[Kind::Linear, Kind::Tail],
            Kind::Once => &[Kind::Once, Kind::Linear, Kind::Tail],
        }
    }

    fn suspends(self) -> bool {
        matches!(self, Kind::Linear | Kind::Once)
    }
}

struct Op {
    name: String,
    kind: Kind,
    params: Vec<T>,
    ret: T,
}

struct Effect {
    name: String,
    ops: Vec<Op>,
    /// A prelude effect: not declared by the program.
    prelude: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FieldTy {
    Int,
    Bool,
    Ref,
    /// A queue of the continuations of op `.0` of the handler's effect, at kind `.1`.
    Queue(usize, Kind),
    /// A box the handler owns, taken and destroyed by its `finally`.
    Box(T),
}

struct Field {
    name: String,
    ty: FieldTy,
    mutable: bool,
}

/// Capabilities by name, each with the index of its effect in `Gen::effects`.
type Caps = Vec<(String, usize)>;

/// Value parameters by name and type.
type Params = [(String, T)];

struct Handler {
    name: String,
    effect: usize,
    /// Δ_inst: each capability's name and effect.
    caps: Caps,
    fields: Vec<Field>,
    shared: bool,
    /// Each op's clause kind, by op index.
    kinds: Vec<Kind>,
    /// Whether it has a `finally` (always, to drain a queue field).
    finally: bool,
    /// The op whose clause starts at a scheduling point though no clause suspends, and whether
    /// by resuming a continuation from its queue `q` (else by installing `Now` and suspending
    /// on it): `declare_sched_handler`.
    schedules: Option<(usize, bool)>,
}

struct Func {
    name: String,
    /// Its type parameters `U0`, `U1`, …: empty for a non-generic `fn`.
    tps: Vec<Bound>,
    caps: Caps,
    params: Vec<(String, T)>,
    ret: T,
    /// One past the highest handler index its body installs, itself or through its calls (0:
    /// none): a handler's code calls only functions below it (`call`), so every run is finite.
    reach: usize,
}

#[derive(Clone)]
struct Local {
    name: String,
    ty: T,
    /// Moved or consumed: a non-copy value read once.
    gone: bool,
    /// Live `&` and `&mut` loans of it: a shared one leaves reads, an exclusive one nothing.
    shared: u32,
    excl: u32,
    /// The loans (local index, exclusive) its value holds, given back at its scope's end.
    holds: Vec<(usize, bool)>,
}

impl Local {
    fn new(name: String, ty: T) -> Self {
        Local {
            name,
            ty,
            gone: false,
            shared: 0,
            excl: 0,
            holds: Vec::new(),
        }
    }
}

const ROOT: [(&str, Kind, T, &str); 4] = [
    ("Throw", Kind::Raise, T::Never, "throw"),
    ("Panic", Kind::Raise, T::Never, "panic"),
    ("Fatal", Kind::Terminal, T::Never, "fatal"),
    ("Stderr", Kind::Tail, T::Unit, "write"),
];

/// `Fatal`'s index in `Gen::effects` (`ROOT`'s order).
const FATAL: usize = 2;

/// The prelude's `Alloc` and `Free` follow `ROOT` in `Gen::effects`: capabilities only, with no
/// op the generator performs (but `new[c]`, `alloc` on an `Alloc`, and a box's `destroy`, which
/// reclaims through a `Free` or `Alloc` in scope). The user effects follow them, from `USER`.
const ALLOC: usize = ROOT.len();
const FREE: usize = ROOT.len() + 1;
const USER: usize = ROOT.len() + 2;

/// The struct with fields `R`: its destruction kind, `copy`, glue (with its capability's
/// effect, if any) and fields.
struct Rec {
    destr: &'static str,
    copy: bool,
    glue: Option<Option<usize>>,
    fields: Vec<(String, T)>,
}

struct Gen<S> {
    rng: S,
    effects: Vec<Effect>,
    handlers: Vec<Handler>,
    funcs: Vec<Func>,
    /// The enum's variants: name and payload (`None`: no payload).
    variants: Vec<(String, Option<T>)>,
    enum_copy: bool,
    /// The struct's destruction kind and glue capability, if it has one.
    strukt: Option<(&'static str, Option<usize>)>,
    /// The struct with fields, if there is one.
    rec: Option<Rec>,
    locals: Vec<Local>,
    scopes: Vec<usize>,
    caps: Caps,
    /// The handler whose clause or `finally` is being written.
    handler: Option<usize>,
    /// Functions the code being written may call: those declared before it.
    callable: usize,
    /// `Func::reach` of the function being written.
    reach: usize,
    fresh: usize,
    budget: u32,
    /// What a value leaving the code being written may borrow: `&x` or `&mut x` of an `Int`
    /// local below `.0`, an `&Int` or `&mut Int` local below `.1` (the locals of the blocks it
    /// leaves are above them).
    floors: (usize, usize),
    /// The floors the next block's value takes as a unit's body (`unit_code`).
    exit_floor: Option<(usize, usize)>,
    /// The loans the statement being written has taken so far (`lend`): a `let` of a value
    /// that may borrow holds them until its scope ends, any other statement gives them back.
    lends: Vec<(usize, bool)>,
    /// The type parameters and capabilities of the generic `fn` being written (`T::Param`).
    tps: Vec<Bound>,
    gcaps: Caps,
    /// The local a generic `fn`'s body returns (or a box `fn`'s): no other production moves or
    /// borrows it.
    keep: Option<usize>,
    /// Whether the program has heap boxes (S6 R4): every box production is off without.
    boxes: bool,
    /// Whether `main`'s body is being written, where a box type may be written `Box[heap]`.
    main: bool,
    /// Whether the program has arena owners (S6 R5): every region production is off without.
    owners: bool,
    /// Whether it has `ownref`, whose result names its owner parameter's region (R-Escape).
    ownref: bool,
    /// The user allocator handlers (S6 R7), by name and effect (`ALLOC` or `FREE`): only in a
    /// program with boxes and no owner (decision 3782 keeps an owner beside them outside).
    allocs: Vec<(String, usize)>,
    /// Each region's owner's name, by region (`T::Owner`): a move renames it.
    regions: Vec<String>,
    /// The regions of the `with o { … }` activations being written, the innermost last.
    active: Vec<u16>,
    /// Whether the next `call` mostly instantiates its callee at a region (`activation`).
    want_region: bool,
    /// Whether the program is deref-only (decision 3522): no `&mut` type, borrow or reborrow,
    /// generic `fn`, box or owner, and the binders of its `match &mut`s only dereferenced
    /// (`*b`, `*b = v`) but now and then (`whole_use`).
    deref: bool,
    /// Whether `home_stmt` declared a struct with a `home` field, beside which a pool is
    /// outside the fragment (`kernel_handle_stmt`).
    homed: bool,
    /// The items the scheduling-point productions write (decision 3600), after the others.
    extra: Vec<String>,
    /// Which of their shared items `extra` declares already (`helper`).
    helpers: Vec<&'static str>,
    /// Whether `main` makes a `D` the body value of a `with` of `Done` (`declare_answer_glue`).
    answer_glue: bool,
    /// Statements of `main` the scheduling-point productions write, before its last.
    sched_main: Vec<String>,
    /// The effect and suspending op `choose_sched_effect` picked for `declare_sched_handler`,
    /// on which the struct's glue mostly suspends.
    sched_glue: Option<(usize, usize)>,
}

impl<S: Source> Gen<S> {
    fn fresh(&mut self, p: &str) -> String {
        self.fresh += 1;
        format!("{p}{}", self.fresh)
    }

    fn pick_idx(&mut self, n: usize) -> Option<usize> {
        (n > 0).then(|| self.rng.below(n))
    }

    // ---------------------------------------------------------------- declarations

    fn declare_effects(&mut self) {
        for (name, kind, ret, op) in ROOT {
            self.effects.push(Effect {
                name: name.into(),
                ops: vec![Op {
                    name: op.into(),
                    kind,
                    params: vec![T::Str],
                    ret,
                }],
                prelude: true,
            });
        }
        for name in ["Alloc", "Free"] {
            self.effects.push(Effect {
                name: name.into(),
                ops: Vec::new(),
                prelude: true,
            });
        }
        // No `&mut Int` parameter in a deref-only program.
        let mu = if self.deref { 0 } else { 2 };
        let n = 1 + self.rng.below(3);
        for e in 0..n {
            let nops = 1 + self.rng.below(2);
            let ops = (0..nops)
                .map(|i| {
                    let kind = [
                        Kind::Tail,
                        Kind::Fallible,
                        Kind::Raise,
                        Kind::Linear,
                        Kind::Once,
                        Kind::Terminal,
                    ][self.rng.weighted(&[4, 2, 2, 2, 3, 1])];
                    let np = self.rng.below(3);
                    let mut params: Vec<T> = (0..np)
                        .map(|_| {
                            let ts = [T::Int, T::Ref, T::Bool, T::MutRef];
                            ts[self.rng.weighted(&[3, 3, 1, mu])]
                        })
                        .collect();
                    let ret = match kind {
                        Kind::Raise | Kind::Terminal if self.rng.chance(0.5) => T::Never,
                        _ => [T::Unit, T::Int, T::Ref][self.rng.weighted(&[2, 3, 2])],
                    };
                    // A clause returning a borrow has a parameter to borrow from (or a field).
                    if ret == T::Ref && !params.contains(&T::Ref) && self.rng.chance(0.9) {
                        params.push(T::Ref);
                    }
                    Op {
                        name: format!("o{e}{i}"),
                        kind,
                        params,
                        ret,
                    }
                })
                .collect();
            self.effects.push(Effect {
                name: format!("E{e}"),
                ops,
                prelude: false,
            });
        }
    }

    fn declare_types(&mut self) {
        // A deref-only program's `match &mut`s need the enum.
        if self.deref || self.rng.chance(0.6) {
            self.enum_copy = self.rng.chance(0.5);
            let n = 2 + self.rng.below(2);
            for i in 0..n {
                let payload = match self.rng.below(3) {
                    0 => None,
                    1 => Some(T::Int),
                    _ => Some(T::Ref),
                };
                self.variants.push((format!("V{i}"), payload));
            }
        }
        if self.rng.chance(0.5) {
            let destr = ["forget", "destruct", "linear"][self.rng.below(3)];
            // Mostly a user effect's capability, which a generic `fn`'s `drops` bound names.
            let glue = (destr == "destruct" && self.rng.chance(0.6)).then(|| {
                if self.rng.chance(0.7) {
                    USER + self.rng.below(self.effects.len() - USER)
                } else {
                    self.rng.below(self.effects.len())
                }
            });
            self.strukt = Some((destr, glue));
        }
        if self.rng.chance(0.5) {
            self.declare_rec();
        }
    }

    /// `Box[_] t` of `t` one of `Rec`, `Strukt` or `Enum`.
    fn boxed(t: T) -> T {
        T::Boxed(match t {
            T::Rec => &T::Rec,
            T::Enum => &T::Enum,
            _ => &T::Strukt,
        })
    }

    /// What a box holds: `R` mostly, `S` or the enum; a linear struct only rarely, as no
    /// form here consumes a box of one (R-Linear).
    fn box_inner(&mut self) -> Option<T> {
        let mut cands = Vec::new();
        if let Some(r) = &self.rec {
            cands.push((T::Rec, r.destr == "linear", 4));
        }
        if let Some((d, _)) = self.strukt {
            cands.push((T::Strukt, d == "linear", 2));
        }
        if !self.variants.is_empty() {
            cands.push((T::Enum, false, 3));
        }
        let linear = self.rng.chance(0.015);
        let w: Vec<u32> = (cands.iter())
            .map(|&(_, lin, w)| if lin && !linear { 0 } else { w })
            .collect();
        if w.iter().all(|&w| w == 0) {
            return None;
        }
        Some(cands[self.rng.weighted(&w)].0)
    }

    /// Box parameters of user ops, now and then: the clause owns and destroys the box.
    fn declare_box_ops(&mut self) {
        if !self.boxes {
            return;
        }
        for e in USER..self.effects.len() {
            for o in 0..self.effects[e].ops.len() {
                if self.rng.chance(0.15)
                    && let Some(t) = self.box_inner()
                {
                    let ps = &mut self.effects[e].ops[o].params;
                    let at = self.rng.below(ps.len() + 1);
                    ps.insert(at, Self::boxed(t));
                }
            }
        }
    }

    /// `R`'s fields, and a kind its fields admit (R-Kinds), but now and then one they do not.
    fn declare_rec(&mut self) {
        let mut pool = vec![T::Int, T::Bool, T::Ref];
        if !self.variants.is_empty() {
            pool.push(T::Enum);
        }
        if self.strukt.is_some() {
            pool.push(T::Strukt);
        }
        let n = 1 + self.rng.below(3);
        let fields: Vec<(String, T)> = (0..n)
            .map(|i| (format!("f{i}"), pool[self.rng.below(pool.len())]))
            .collect();
        let rank = |d: &str| {
            ["forget", "destruct", "linear"]
                .iter()
                .position(|x| *x == d)
        };
        let need = (fields.iter())
            .filter_map(|&(_, t)| match (t, self.strukt) {
                (T::Strukt, Some((d, _))) => rank(d),
                _ => Some(0),
            })
            .max()
            .unwrap_or(0);
        let destr = if self.rng.chance(0.95) {
            ["forget", "destruct", "linear"][need + self.rng.below(3 - need)]
        } else {
            ["forget", "destruct", "linear"][self.rng.below(3)]
        };
        // Glue may consume a linear field through `self.f`, or owe it (R-Linear clause 5).
        let glue = (destr == "destruct" && self.rng.chance(0.5)).then(|| {
            self.rng
                .chance(0.5)
                .then(|| self.rng.below(self.effects.len()))
        });
        let plain = fields
            .iter()
            .all(|&(_, t)| t != T::Strukt && self.copyable(t));
        let copy = (destr == "forget" && glue.is_none() && plain && self.rng.chance(0.4))
            || self.rng.chance(0.02);
        self.rec = Some(Rec {
            destr,
            copy,
            glue,
            fields,
        });
    }

    /// `R { … }`, its fields in some order, rarely one missing (W-Arity) or given twice
    /// (W-Name); each operand may perform or call, and is pending while later ones run.
    fn rec_lit(&mut self, d: u32) -> String {
        let Some(mut fs) = self.rec.as_ref().map(|r| r.fields.clone()) else {
            return "()".into();
        };
        for i in (1..fs.len()).rev() {
            fs.swap(i, self.rng.below(i + 1));
        }
        if fs.len() > 1 && self.rng.chance(0.03) {
            fs.pop();
        } else if self.rng.chance(0.03) {
            fs.push(fs[0].clone());
        }
        let inits: Vec<String> = (fs.into_iter())
            .map(|(f, t)| {
                let v = match t {
                    T::Strukt => match self.local(T::Strukt) {
                        Some(i) if self.rng.chance(0.5) => self.read(i),
                        _ => "S {}".into(),
                    },
                    _ => self.expr(t, d.saturating_sub(1)),
                };
                format!("{f}: {v}")
            })
            .collect();
        format!("R {{ {} }}", inits.join(", "))
    }

    fn declare_handlers(&mut self) {
        let n = 1 + self.rng.below(4);
        for i in 0..n {
            let effect = if self.rng.chance(0.2) {
                0
            } else {
                USER + self.rng.below(self.effects.len() - USER)
            };
            let ncaps = self.rng.weighted(&[5, 3, 1]);
            let mut caps: Caps = (0..ncaps)
                .map(|j| (format!("d{j}"), self.rng.below(self.effects.len())))
                .collect();
            let ops = self.effects[effect].ops.len();
            let kinds: Vec<Kind> = (0..ops)
                .map(|o| {
                    let ks = self.effects[effect].ops[o].kind.clause_kinds();
                    // Mostly the declared kind; a stricter one now and then.
                    if ks.len() > 1 && self.rng.chance(0.25) {
                        ks[1 + self.rng.below(ks.len() - 1)]
                    } else {
                        ks[0]
                    }
                })
                .collect();
            // A `terminal` clause ends in an outer terminal op (R-Conform).
            if kinds.contains(&Kind::Terminal) && self.rng.chance(0.9) {
                caps.push(("df".into(), FATAL));
            }
            // A clause resuming outside its tail takes its frame from Δ_inst's `Alloc`
            // (R-FrameAlloc clauses 6–7; `clause_body`).
            if kinds.iter().any(|k| k.suspends())
                && !caps.iter().any(|c| c.1 == ALLOC)
                && self.rng.chance(0.5)
            {
                caps.push(("al".into(), ALLOC));
            }
            // An op's box parameter, or the handler's own box field, is destroyed through
            // Δ_inst's `Alloc` or `Free`, and its glue's capability; without them it is
            // R-DropRow: rarely.
            let box_ops: Vec<T> = (self.effects[effect].ops.iter())
                .flat_map(|o| o.params.iter().copied())
                .filter(|t| matches!(t, T::Boxed(_)))
                .collect();
            let box_field = if self.boxes && self.rng.chance(0.2) {
                self.box_inner()
            } else {
                None
            };
            if (!box_ops.is_empty() || box_field.is_some())
                && !caps.iter().any(|c| matches!(c.1, ALLOC | FREE))
                && self.rng.chance(0.95)
            {
                caps.push(("ba".into(), [ALLOC, FREE][self.rng.weighted(&[7, 3])]));
            }
            for t in box_ops.into_iter().chain(box_field.map(Self::boxed)) {
                if let Some(e) = self.glue_effect(t)
                    && !caps.iter().any(|c| c.1 == e)
                    && self.rng.chance(0.9)
                {
                    caps.push((format!("bg{}", caps.len()), e));
                }
            }
            let mut fields = Vec::new();
            for f in 0..self.rng.below(3) {
                let ty = [FieldTy::Int, FieldTy::Bool, FieldTy::Ref][self.rng.weighted(&[3, 1, 2])];
                fields.push(Field {
                    name: format!("f{f}"),
                    ty,
                    mutable: self.rng.chance(0.6),
                });
            }
            let parked: Vec<usize> = (0..kinds.len()).filter(|&o| kinds[o].suspends()).collect();
            let queued = parked.first().is_some_and(|_| self.rng.chance(0.5));
            if queued {
                let o = parked[0];
                fields.push(Field {
                    name: "q".into(),
                    ty: FieldTy::Queue(o, kinds[o]),
                    mutable: true,
                });
            }
            if let Some(t) = box_field {
                fields.push(Field {
                    name: "bx".into(),
                    ty: FieldTy::Box(Self::boxed(t)),
                    mutable: false,
                });
            }
            self.handlers.push(Handler {
                name: format!("H{i}"),
                effect,
                caps,
                fields,
                shared: self.rng.chance(0.15),
                kinds,
                finally: queued || box_field.is_some() || self.rng.chance(0.3),
                schedules: None,
            });
        }
    }

    fn declare_funcs(&mut self) {
        // A program with a scheduling handler has a generic function (`choose_sched_effect`).
        let sched = self.sched_glue.is_some();
        let n = self.rng.below(4).max(usize::from(sched));
        for i in 0..n {
            if (sched && i == 0) || (!self.deref && self.rng.chance(0.4)) {
                self.declare_generic(i);
                continue;
            }
            if self.boxes
                && self.rng.chance(0.4)
                && let Some(t) = self.box_inner()
            {
                self.declare_box_fn(i, Self::boxed(t));
                continue;
            }
            if self.owners && self.rng.chance(0.35) {
                self.declare_ref_fn(i);
                continue;
            }
            let ncaps = self.rng.weighted(&[3, 3, 1]);
            let mut caps: Caps = (0..ncaps)
                .map(|j| (format!("c{j}"), self.rng.below(self.effects.len())))
                .collect();
            // An `Alloc` an activation may give as `o.alloc` (R-Home clause 4).
            if self.owners && !caps.iter().any(|c| c.1 == ALLOC) && self.rng.chance(0.3) {
                caps.push((format!("c{ncaps}"), ALLOC));
            }
            let mu = if self.deref { 0 } else { 2 };
            let np = self.rng.below(3);
            let mut params: Vec<(String, T)> = (0..np)
                .map(|j| {
                    let ts = [T::Int, T::Ref, T::Bool, T::MutRef];
                    (format!("a{j}"), ts[self.rng.weighted(&[3, 3, 1, mu])])
                })
                .collect();
            let ret = [T::Int, T::Ref, T::Unit, T::MutRef][self.rng.weighted(&[4, 2, 1, mu / 2])];
            if ret == T::Ref && params.iter().all(|p| p.1 != T::Ref) && self.rng.chance(0.9) {
                params.push((format!("a{np}"), T::Ref));
            }
            // An `&mut Int` result borrows from an `&mut Int` parameter.
            if ret == T::MutRef && params.iter().all(|p| p.1 != T::MutRef) {
                params.push((format!("a{np}"), T::MutRef));
            }
            self.funcs.push(Func {
                name: format!("g{i}"),
                tps: Vec::new(),
                caps,
                params,
                ret,
                reach: 0,
            });
        }
    }

    /// A box `fn` (S6 R4): mostly a box parameter `bt`, and a result `bt` (mostly that
    /// parameter, handed back: `generic_body`'s `keep`), `Int` or `Unit`. A box it destroys
    /// needs its `Alloc` or `Free`, one it makes its `Alloc`: rarely missing (R-DropRow, W-Name).
    fn declare_box_fn(&mut self, i: usize, bt: T) {
        let ncaps = self.rng.weighted(&[3, 3, 1]);
        let mut caps: Caps = (0..ncaps)
            .map(|j| (format!("c{j}"), self.rng.below(self.effects.len())))
            .collect();
        let np = self.rng.below(2);
        let mut params: Vec<T> = (0..np)
            .map(|_| [T::Int, T::Ref, T::Bool, T::MutRef][self.rng.weighted(&[3, 3, 1, 2])])
            .collect();
        let held = self.rng.chance(0.8);
        if held {
            params.insert(self.rng.below(np + 1), bt);
        }
        let ret = [bt, T::Int, T::Unit][self.rng.weighted(&[3, 2, 1])];
        let has = |e: usize| caps.iter().any(|c| c.1 == e);
        let want = if ret == bt && !held {
            Some(ALLOC)
        } else if held && ret != bt {
            Some([ALLOC, FREE][self.rng.weighted(&[2, 1])])
        } else {
            self.rng.chance(0.4).then_some(ALLOC)
        };
        if let Some(e) = want
            && !has(ALLOC)
            && !(e == FREE && has(FREE))
            && self.rng.chance(0.95)
        {
            caps.push((format!("c{}", caps.len()), e));
        }
        // The box parameter it destroys runs its glue, on that capability.
        if held
            && ret != bt
            && let Some(e) = self.glue_effect(bt)
            && !caps.iter().any(|c| c.1 == e)
            && self.rng.chance(0.9)
        {
            caps.push((format!("c{}", caps.len()), e));
        }
        self.funcs.push(Func {
            name: format!("g{i}"),
            tps: Vec::new(),
            caps,
            params: (params.into_iter().enumerate())
                .map(|(j, t)| (format!("a{j}"), t))
                .collect(),
            ret,
            reach: 0,
        });
    }

    /// A `Ref` `fn` (S6 R5): a parameter `Ref[_] t` (now and then two), now and then an `Int`,
    /// and mostly an `Alloc`, so a call instantiates its `_` at a region by `o.alloc` or by the
    /// argument's type; its result an `Int` read through it, the parameter handed back, or
    /// `Unit`.
    fn declare_ref_fn(&mut self, i: usize) {
        let rt = T::RRef(Self::stat(self.ref_inner()), AMB);
        let ncaps = self.rng.weighted(&[3, 2, 1]);
        let mut caps: Caps = (0..ncaps)
            .map(|j| (format!("c{j}"), self.rng.below(self.effects.len())))
            .collect();
        if !caps.iter().any(|c| c.1 == ALLOC) && self.rng.chance(0.5) {
            caps.push((format!("c{}", caps.len()), ALLOC));
        }
        let mut params = vec![rt];
        if self.rng.chance(0.2) {
            params.push(rt);
        }
        if self.rng.chance(0.3) {
            params.insert(self.rng.below(params.len() + 1), T::Int);
        }
        let ret = [T::Int, rt, T::Unit][self.rng.weighted(&[5, 2, 1])];
        self.funcs.push(Func {
            name: format!("g{i}"),
            tps: Vec::new(),
            caps,
            params: (params.into_iter().enumerate())
                .map(|(j, t)| (format!("a{j}"), t))
                .collect(),
            ret,
            reach: 0,
        });
    }

    /// `t` (`Int`, `Rec`, `Enum` or `Strukt`) as what a `Box` or `Ref` holds.
    fn stat(t: T) -> &'static T {
        match t {
            T::Rec => &T::Rec,
            T::Enum => &T::Enum,
            T::Strukt => &T::Strukt,
            _ => &T::Int,
        }
    }

    /// What `alloc_ref`/`leak_ref` places in a region: an `Int`, `R`, the enum or `S`, one
    /// needing no destruction (`region_safe`) but now and then (R-RegionRef, R-Forget).
    fn ref_inner(&mut self) -> T {
        let mut cands = vec![(T::Int, 4)];
        if self.rec.is_some() {
            cands.push((T::Rec, 6));
        }
        if !self.variants.is_empty() {
            cands.push((T::Enum, 1));
        }
        if self.strukt.is_some() {
            cands.push((T::Strukt, 1));
        }
        let any = self.rng.chance(0.03);
        let w: Vec<u32> = (cands.iter())
            .map(|&(t, w)| if any || self.region_safe(t) { w } else { 0 })
            .collect();
        cands[self.rng.weighted(&w)].0
    }

    /// Whether a `t` needs no destruction, which an arena's value must not (R-RegionRef).
    fn region_safe(&self, t: T) -> bool {
        let s = self.strukt.is_none_or(|s| s.0 == "forget");
        match t {
            T::Strukt => s,
            T::Rec => (self.rec.as_ref()).is_some_and(|r| {
                r.destr == "forget" && (s || r.fields.iter().all(|f| f.1 != T::Strukt))
            }),
            _ => true,
        }
    }

    /// The effect the glue of what box `bt` holds performs on, if it takes a capability.
    fn glue_effect(&self, bt: T) -> Option<usize> {
        match bt {
            T::Boxed(t) => match self.kind_of(*t) {
                Some((_, Some(Some(e)))) => Some(e),
                _ => None,
            },
            _ => None,
        }
    }

    /// A generic `fn` (decision 2760): one or two type parameters bounded by `bound`, its own
    /// capabilities mostly of user effects (a glue's effect, or one a handler serves, so a
    /// caller can supply it), now and then two of one effect, either first (decision 1490);
    /// its parameters are values of its type parameters, `&` and `&mut` borrows of them, and
    /// now and then an `Int`; its result one of them, an `Int` or `Unit`.
    fn declare_generic(&mut self, i: usize) {
        let glues: Vec<usize> = [
            self.strukt.and_then(|s| s.1),
            self.rec.as_ref().and_then(|r| r.glue.flatten()),
        ]
        .into_iter()
        .flatten()
        .collect();
        let served: Vec<usize> = self.handlers.iter().map(|h| h.effect).collect();
        let ncaps = self.rng.weighted(&[1, 4, 3, 1]);
        let mut effs: Vec<usize> = (0..ncaps)
            .map(|_| match self.rng.weighted(&[3, 4, 1, 1]) {
                0 if !glues.is_empty() => glues[self.rng.below(glues.len())],
                1 => served[self.rng.below(served.len())],
                3 => self.rng.below(self.effects.len()),
                _ => USER + self.rng.below(self.effects.len() - USER),
            })
            .collect();
        // Mostly a capability of the scheduling handler's effect, where there is one.
        if let Some((e, _)) = self.sched_glue
            && !effs.contains(&e)
            && self.rng.chance(0.7)
        {
            effs.push(e);
        }
        if !effs.is_empty() && self.rng.chance(0.15) {
            let e = effs[self.rng.below(effs.len())];
            let at = self.rng.below(effs.len() + 1);
            effs.insert(at, e);
        }
        let caps: Caps = (effs.into_iter().enumerate())
            .map(|(j, e)| (format!("c{j}"), e))
            .collect();
        let ntps = 1 + u8::from(self.rng.chance(0.35));
        let tps: Vec<Bound> = (0..ntps).map(|_| self.bound(&caps)).collect();
        // A linear value has no consuming form here (`discard` may abandon a `Cont`, R-Linear):
        // the body returns it, so one linear type parameter at most is passed by value.
        let mut linear = None;
        let mut params = Vec::new();
        for k in 0..ntps {
            let mut t =
                [T::Param(k), T::ParamRef(k), T::ParamMut(k)][self.rng.weighted(&[8, 1, 1])];
            if tps[usize::from(k)].rank() == 2 && t == T::Param(k) {
                if linear.is_some() && self.rng.chance(0.97) {
                    t = T::ParamMut(k);
                } else {
                    linear = linear.or(Some(k));
                }
            }
            params.push(t);
            if self.rng.chance(0.25) {
                params.push(T::ParamRef(k));
            }
        }
        if self.rng.chance(0.2) {
            params.insert(self.rng.below(params.len() + 1), T::Int);
        }
        let vals: Vec<u8> = (0..ntps)
            .filter(|&k| params.contains(&T::Param(k)))
            .collect();
        let ret = match (linear, self.rng.weighted(&[4, 4, 2])) {
            (Some(k), _) if self.rng.chance(0.95) => T::Param(k),
            (_, 0) if !vals.is_empty() => T::Param(vals[self.rng.below(vals.len())]),
            (_, 2) => T::Unit,
            _ => T::Int,
        };
        self.funcs.push(Func {
            name: format!("g{i}"),
            tps,
            caps,
            params: (params.into_iter().enumerate())
                .map(|(j, t)| (format!("a{j}"), t))
                .collect(),
            ret,
            reach: 0,
        });
    }

    /// A type parameter's bounds over a `fn`'s capabilities: `drops` names one or two of them
    /// (but `Alloc` and `Free`, which free a region: outside the fragment), none (`drops {}`),
    /// or is left to inference; rarely `copy` with a non-empty `drops` or a `destruct` or
    /// `linear` kind (R-TypeBound).
    fn bound(&mut self, caps: &Caps) -> Bound {
        let named: Vec<usize> = (0..caps.len())
            .filter(|&j| !(ALLOC..USER).contains(&caps[j].1))
            .collect();
        let destr = [None, Some("forget"), Some("destruct"), Some("linear")]
            [self.rng.weighted(&[4, 2, 2, 2])];
        let copy =
            (destr.is_none_or(|d| d == "forget") && self.rng.chance(0.3)) || self.rng.chance(0.01);
        let portable = self.rng.chance(0.25);
        let n = named.len();
        let drops = if n > 0 && (!copy || self.rng.chance(0.02)) && self.rng.chance(0.6) {
            let mut ds = vec![named[self.rng.below(n)]];
            let j = named[self.rng.below(n)];
            if !ds.contains(&j) && self.rng.chance(0.3) {
                ds.push(j);
            }
            Some(ds)
        } else if self.rng.chance(0.2) {
            Some(Vec::new())
        } else {
            None
        };
        Bound {
            destr,
            copy,
            portable,
            drops,
        }
    }

    // ---------------------------------------------------------------- types and names

    fn ty(&self, t: T) -> String {
        match t {
            T::Unit => "Unit".into(),
            T::Int => "Int".into(),
            T::Bool => "Bool".into(),
            T::Str => "Str".into(),
            T::Ref => "&Int".into(),
            T::MutRef => "&mut Int".into(),
            T::Enum => "N".into(),
            T::Strukt => "S".into(),
            T::Rec => "R".into(),
            T::Param(k) => format!("U{k}"),
            T::ParamRef(k) => format!("&U{k}"),
            T::ParamMut(k) => format!("&mut U{k}"),
            T::Boxed(t) => format!("Box[_] {}", self.ty(*t)),
            T::Owner(_) => "Arena".into(),
            T::RBox(t, r) => format!("Box[{}] {}", self.region(r), self.ty(*t)),
            T::RRef(t, r) => format!("Ref[{}] {}", self.region(r), self.ty(*t)),
            T::Never => "!".into(),
        }
    }

    fn field_ty(&self, h: usize, f: FieldTy) -> String {
        match f {
            FieldTy::Int => "Int".into(),
            FieldTy::Bool => "Bool".into(),
            FieldTy::Ref => "&Int".into(),
            FieldTy::Box(t) => self.ty(t),
            FieldTy::Queue(o, k) => {
                let op = &self.effects[self.handlers[h].effect].ops[o];
                format!("Queue[{}, {}]", self.ty(op.ret), k.word())
            }
        }
    }

    fn copyable(&self, t: T) -> bool {
        match t {
            T::Enum => self.enum_copy,
            T::Strukt | T::MutRef | T::ParamMut(_) | T::Boxed(_) | T::Owner(_) | T::RBox(..) => {
                false
            }
            T::Rec => self.rec.as_ref().is_some_and(|r| r.copy),
            T::Param(k) => self.tps.get(usize::from(k)).is_some_and(|b| b.copy),
            _ => true,
        }
    }

    /// What R-TypeBound clause 5 reads off a type argument: its destruction rank (as
    /// `Bound::rank`), `copy`, `portable`, and the effects its drop glue performs on (the
    /// caller's own parameter: those of the capabilities its `drops` bound names).
    fn facts(&self, t: T) -> (usize, bool, bool, Vec<usize>) {
        let rank = |d: &str| match d {
            "forget" => 0,
            "linear" => 2,
            _ => 1,
        };
        match t {
            T::Enum => (0, self.enum_copy, true, Vec::new()),
            T::Strukt => match self.strukt {
                Some((d, g)) => (rank(d), false, true, g.into_iter().collect()),
                None => (0, false, true, Vec::new()),
            },
            T::Rec => match &self.rec {
                Some(r) => {
                    let held = r.fields.iter().any(|f| f.1 == T::Strukt);
                    let inner = self.strukt.and_then(|s| s.1).filter(|_| held);
                    let effs = r.glue.flatten().into_iter().chain(inner).collect();
                    (rank(r.destr), r.copy, true, effs)
                }
                None => (0, false, true, Vec::new()),
            },
            T::Param(k) => match self.tps.get(usize::from(k)) {
                Some(b) => {
                    let ds = b.drops.iter().flatten();
                    let effs = ds.filter_map(|&j| self.gcaps.get(j)).map(|c| c.1);
                    (b.rank(), b.copy, b.portable, effs.collect())
                }
                None => (1, false, false, Vec::new()),
            },
            T::MutRef | T::ParamMut(_) => (0, false, true, Vec::new()),
            // Never `copy`; its glue is what it holds' (and the heap's `free`, which no `drops`
            // here names: `targ`).
            T::Boxed(t) => {
                let (rank, _, portable, effs) = self.facts(*t);
                (rank, false, portable, effs)
            }
            _ => (0, true, true, Vec::new()),
        }
    }

    /// `U{k}: bounds`, as R-TypeBound clause 1 writes them.
    fn tparam(&self, k: usize, b: &Bound, caps: &Caps) -> String {
        let mut words: Vec<String> = b.destr.iter().map(|d| d.to_string()).collect();
        if b.copy {
            words.push("copy".into());
        }
        if b.portable {
            words.push("portable".into());
        }
        if let Some(ds) = &b.drops {
            let cs: Vec<&str> = ds.iter().map(|&j| caps[j].0.as_str()).collect();
            words.push(format!("drops {{{}}}", cs.join(", ")));
        }
        if words.is_empty() {
            format!("U{k}")
        } else {
            format!("U{k}: {}", words.join(" "))
        }
    }

    // ---------------------------------------------------------------- scopes

    fn push_scope(&mut self) {
        self.scopes.push(self.locals.len());
    }

    /// Closes the innermost scope, consuming the structs and type parameter values it leaves
    /// (most of the time) and giving back the loans its locals hold.
    fn pop_scope(&mut self, out: &mut Vec<String>) {
        let start = self.scopes.pop().unwrap_or(0);
        for i in start..self.locals.len() {
            if self.owed(i) && self.rng.chance(0.95) {
                let s = self.consume(i);
                out.push(s);
            }
        }
        let held: Vec<(usize, bool)> = (self.locals[start.min(self.locals.len())..].iter())
            .flat_map(|l| l.holds.iter().copied())
            .filter(|&(i, _)| i < start)
            .collect();
        self.release(held);
        self.locals.truncate(start);
        // Loans of the closed scope's locals end with them.
        self.lends.retain(|&(i, _)| i < start);
        for l in &mut self.locals {
            l.holds.retain(|&(i, _)| i < start);
        }
    }

    /// Takes a loan of local `i`, held by the statement being written (`stmt`).
    fn lend(&mut self, i: usize, excl: bool) {
        if excl {
            self.locals[i].excl += 1;
        } else {
            self.locals[i].shared += 1;
        }
        self.lends.push((i, excl));
    }

    /// Gives back loans.
    fn release(&mut self, loans: Vec<(usize, bool)>) {
        for (i, excl) in loans {
            let l = &mut self.locals[i];
            if excl {
                l.excl -= 1;
            } else {
                l.shared -= 1;
            }
        }
    }

    /// The loans taken since `mark`, now held by local `i`'s value.
    fn hold_since(&mut self, mark: usize, i: usize) {
        let made: Vec<(usize, bool)> = self.lends.drain(mark..).collect();
        self.locals[i].holds.extend(made);
    }

    /// The destruction kind of a `t` (`Rec`, `Strukt` or `Enum`) and the effect its glue's
    /// capability is of (`Some(None)`: glue without one); for `R` without glue of its own, the
    /// pool its `S` fields' glue draws from.
    fn kind_of(&self, t: T) -> Option<(&'static str, Option<Option<usize>>)> {
        match (t, &self.rec) {
            (T::Rec, Some(r)) => {
                let held = r.fields.iter().any(|&(_, t)| t == T::Strukt);
                let pool = match (r.glue, self.strukt) {
                    (None, Some((_, Some(e)))) if held => Some(Some(e)),
                    (g, _) => g,
                };
                Some((r.destr, pool))
            }
            (T::Enum, _) => Some(("forget", None)),
            _ => self.strukt.map(|(d, g)| (d, g.map(Some))),
        }
    }

    fn consume_struct(&mut self, i: usize) -> String {
        self.locals[i].gone = true;
        let name = self.locals[i].name.clone();
        match self.kind_of(self.locals[i].ty) {
            Some(("linear", _)) => format!("discard {name};"),
            Some(("forget", _)) => format!("forget {name};"),
            Some((_, Some(Some(e)))) => match self.cap_of(e) {
                Some(c) => format!("destroy[{c}] {name};"),
                None => format!("destroy {name};"),
            },
            _ => format!("destroy {name};"),
        }
    }

    /// Whether the capability a `t`'s glue performs on is in scope (else its `destroy` here is
    /// R-DropRow).
    fn glue_ready(&self, t: T) -> bool {
        match self.kind_of(t) {
            Some((_, Some(Some(e)))) => self.caps.iter().any(|c| c.1 == e),
            _ => true,
        }
    }

    /// A `Free` or `Alloc` in scope, which a box's `destroy` reclaims through.
    fn free_cap(&mut self) -> Option<String> {
        let ids: Vec<usize> = (0..self.caps.len())
            .filter(|&i| matches!(self.caps[i].1, ALLOC | FREE))
            .collect();
        let i = self.pick_idx(ids.len())?;
        Some(self.caps[ids[i]].0.clone())
    }

    /// How a type names region `r`: its owner's name, `_` for `AMB`.
    fn region(&self, r: u16) -> String {
        match self.regions.get(usize::from(r)) {
            Some(o) => o.clone(),
            None => "_".into(),
        }
    }

    /// Region `r`'s capability `o.alloc` or `o.free` (Syntax.lean `regionCap?`).
    fn region_cap(&self, r: u16, alloc: bool) -> String {
        let w = if alloc { "alloc" } else { "free" };
        format!("{}.{w}", self.region(r))
    }

    /// The live owner local of region `r`.
    fn owner(&self, r: u16) -> Option<usize> {
        (0..self.locals.len()).find(|&i| self.locals[i].ty == T::Owner(r) && !self.locals[i].gone)
    }

    /// Whether the region a box or `Ref` of type `t` is in is live (`_` always is).
    fn live(&self, t: T) -> bool {
        match t {
            T::RBox(_, r) | T::RRef(_, r) => r == AMB || self.owner(r).is_some(),
            _ => true,
        }
    }

    /// The regions with a live owner, by owner local.
    fn live_owners(&self) -> Vec<usize> {
        (0..self.locals.len())
            .filter(|&i| matches!(self.locals[i].ty, T::Owner(_)) && !self.locals[i].gone)
            .collect()
    }

    /// Region `r`'s `o.alloc` where its activation is the innermost; elsewhere `None` (but now
    /// and then: R-Owner).
    fn region_alloc(&mut self, r: u16) -> Option<String> {
        let ok = self.active.last() == Some(&r) || self.rng.chance(0.01);
        (ok && self.owner(r).is_some()).then(|| self.region_cap(r, true))
    }

    /// Consumes box local `i`: `destroy b`, its glue's capability and the heap's `free` found
    /// in scope, or `destroy[…]` listing either or both (one left out is still found; where
    /// a glue takes a `Free` or `Alloc`, the one listed is of its effect; for a box in an
    /// owner's region, its owner's `o.free`), or `forget b` of a box of a `forget` value; now
    /// and then `discard b` (R-Forget, R-Linear) or `forget b` of another (R-Forget).
    fn consume_box(&mut self, i: usize) -> String {
        self.locals[i].gone = true;
        let b = self.locals[i].name.clone();
        let (t, region) = match self.locals[i].ty {
            T::Boxed(t) => (t, None),
            T::RBox(t, r) => (t, Some(r)),
            _ => return format!("destroy {b};"),
        };
        let (destr, pool) = self.kind_of(*t).unwrap_or(("forget", None));
        if self.rng.chance(0.005) {
            return format!("{} {b};", ["discard", "forget"][self.rng.below(2)]);
        }
        match self
            .rng
            .weighted(&[4, 5, if destr == "forget" { 3 } else { 0 }])
        {
            0 => format!("destroy {b};"),
            1 => {
                // An `Alloc` listed where any glue of the program takes a `Free` is outside the
                // fragment (`weir kernel` cannot tell which glue the list serves).
                let free_glue = self.strukt.is_some_and(|s| s.1 == Some(FREE))
                    || (self.rec.as_ref()).is_some_and(|r| r.glue == Some(Some(FREE)));
                let mut cs = Vec::new();
                if let Some(Some(e)) = pool
                    && !(free_glue && e == ALLOC)
                    && self.rng.chance(0.8)
                    && let Some(c) = self.cap_of(e)
                {
                    cs.push(c);
                }
                let reclaim = match pool {
                    _ if region.is_some() => region.map(|r| self.region_cap(r, false)),
                    _ if free_glue => self.cap_of(FREE),
                    Some(Some(e @ (ALLOC | FREE))) => self.cap_of(e),
                    _ => self.free_cap(),
                };
                if let Some(c) = reclaim
                    && !cs.contains(&c)
                    && self.rng.chance(0.8)
                {
                    cs.push(c);
                }
                self.shuffle(&mut cs);
                format!("destroy[{}] {b};", cs.join(", "))
            }
            _ => format!("forget {b};"),
        }
    }

    /// Whether local `i` is a struct or type parameter value still to be consumed (but the one
    /// a generic body returns).
    fn owed(&self, i: usize) -> bool {
        let l = &self.locals[i];
        matches!(
            l.ty,
            T::Strukt | T::Rec | T::Param(_) | T::Boxed(_) | T::RBox(..)
        ) && !l.gone
            && self.keep != Some(i)
    }

    fn consume(&mut self, i: usize) -> String {
        match self.locals[i].ty {
            T::Param(k) => {
                self.locals[i].gone = true;
                let x = self.locals[i].name.clone();
                self.consume_named(&x, k, 2)
            }
            T::Boxed(_) | T::RBox(..) => self.consume_box(i),
            _ => self.consume_struct(i),
        }
    }

    /// Statements consuming `x: U{k}`: mostly what its bound asks (`discard` of a linear one,
    /// `forget` of a `forget` one, else `destroy`), through a rebinding `let y: U = x;`, or
    /// differently in the branches of an `if`; now and then a form the bound refuses
    /// (R-Forget, `discard` of a value that is not linear, `destroy` of a linear one).
    fn consume_named(&mut self, x: &str, k: u8, depth: u32) -> String {
        let rank = self.tps[usize::from(k)].rank();
        let nest = if depth > 0 { 2 } else { 0 };
        match self.rng.weighted(&[24, 4, 1, 1, nest * 2, nest * 2]) {
            0 => match rank {
                2 => format!("discard {x};"),
                0 if self.rng.chance(0.7) => format!("forget {x};"),
                _ => self.destroy_param(x, k),
            },
            1 => self.destroy_param(x, k),
            2 => format!("forget {x};"),
            3 => format!("discard {x};"),
            4 => {
                let y = self.fresh("y");
                let c = self.consume_named(&y, k, depth - 1);
                format!("let {y}: U{k} = {x}; {c}")
            }
            _ => {
                let c = self.boolean(0);
                let a = self.consume_named(x, k, depth - 1);
                let b = self.consume_named(x, k, depth - 1);
                format!("if {c} {{ {a} () }} else {{ {b} () }};")
            }
        }
    }

    /// `destroy x` of `x: U{k}` with pools over the generic `fn`'s capabilities (R-TypeBound
    /// clause 7, R-DropRow clause 17, decision 1490): none, the `drops` bound's in order or
    /// shuffled, another capability of a bound one's effect first, `[]`, any of them, or a
    /// `with` of a handler of a bound capability's effect around it, whose capability is then
    /// the innermost: mostly, where there is one, a handler with no suspending clause whose
    /// clause reaches a scheduling point (`declare_sched_handler`; decision 2863's view).
    fn destroy_param(&mut self, x: &str, k: u8) -> String {
        let drops = (self.tps[usize::from(k)].drops.clone()).unwrap_or_default();
        let caps = self.gcaps.clone();
        let rivals: Vec<usize> = (0..caps.len())
            .filter(|o| !drops.contains(o) && drops.iter().any(|&j| caps[j].1 == caps[*o].1))
            .collect();
        let installs: Vec<(usize, usize)> = (drops.iter())
            .flat_map(|&j| (0..self.handlers.len()).map(move |h| (j, h)))
            .filter(|&(j, h)| self.handlers[h].effect == caps[j].1)
            .collect();
        let scheds: Vec<(usize, usize)> = (installs.iter().copied())
            .filter(|&(_, h)| self.handlers[h].schedules.is_some())
            .collect();
        let mut pool = drops.clone();
        let form = self.rng.weighted(&[
            4,
            5,
            2,
            if rivals.is_empty() { 0 } else { 1 },
            1,
            match (installs.is_empty(), scheds.is_empty()) {
                (true, _) => 0,
                (false, true) => 3,
                (false, false) => 6,
            },
            1,
        ]);
        match form {
            0 => return format!("destroy {x};"),
            2 => self.shuffle(&mut pool),
            3 => pool.insert(0, rivals[self.rng.below(rivals.len())]),
            4 => pool.clear(),
            5 => {
                let (j, h) = if !scheds.is_empty() && self.rng.chance(0.7) {
                    scheds[self.rng.below(scheds.len())]
                } else {
                    installs[self.rng.below(installs.len())]
                };
                let Some((w, head)) = self.with_head(h) else {
                    return format!("destroy {x};");
                };
                let inner = if self.rng.chance(0.4) {
                    format!("destroy[{}] {x};", caps[j].0)
                } else {
                    format!("destroy {x};")
                };
                let z = self.fresh("z");
                return format!(
                    "let {z} = with {w} = {head} {{ {inner} {} }};",
                    self.rng.below(10)
                );
            }
            6 => {
                pool = (0..caps.len()).filter(|_| self.rng.chance(0.5)).collect();
                self.shuffle(&mut pool);
            }
            _ => {}
        }
        let cs: Vec<&str> = pool.iter().map(|&j| caps[j].0.as_str()).collect();
        format!("destroy[{}] {x};", cs.join(", "))
    }

    fn shuffle<X>(&mut self, xs: &mut [X]) {
        for i in (1..xs.len()).rev() {
            xs.swap(i, self.rng.below(i + 1));
        }
    }

    fn declare(&mut self, ty: T) -> String {
        let name = self.fresh("x");
        self.locals.push(Local::new(name.clone(), ty));
        name
    }

    /// A live local of type `t`, not lent exclusively.
    fn local(&mut self, t: T) -> Option<usize> {
        self.local_below(t, usize::MAX)
    }

    /// A live local of type `t` below `floor`, not lent exclusively.
    fn local_below(&mut self, t: T, floor: usize) -> Option<usize> {
        self.pick_local(t, floor, |l| l.excl == 0)
    }

    /// A live local of type `t` below `floor`, not lent at all: one `&mut` may borrow, move,
    /// or write through.
    fn free_below(&mut self, t: T, floor: usize) -> Option<usize> {
        self.pick_local(t, floor, |l| l.excl == 0 && l.shared == 0)
    }

    fn pick_local(&mut self, t: T, floor: usize, ok: impl Fn(&Local) -> bool) -> Option<usize> {
        // A box or `Ref` of a released region is used only where a production means it to be.
        let ids: Vec<usize> = (0..self.locals.len().min(floor))
            .filter(|&i| self.locals[i].ty == t && !self.locals[i].gone && ok(&self.locals[i]))
            .filter(|&i| self.live(self.locals[i].ty))
            .collect();
        let i = self.pick_idx(ids.len())?;
        Some(ids[i])
    }

    fn read(&mut self, i: usize) -> String {
        if !self.copyable(self.locals[i].ty) {
            self.locals[i].gone = true;
        }
        self.locals[i].name.clone()
    }

    /// A capability in scope of effect `e`.
    fn cap_of(&mut self, e: usize) -> Option<String> {
        let ids: Vec<usize> = (0..self.caps.len())
            .filter(|&i| self.caps[i].1 == e)
            .collect();
        let i = self.pick_idx(ids.len())?;
        Some(self.caps[ids[i]].0.clone())
    }

    /// A field of the handler whose code this is, of type `f`.
    fn self_field(&mut self, f: FieldTy) -> Option<(String, bool)> {
        let h = self.handler?;
        let ids: Vec<usize> = (0..self.handlers[h].fields.len())
            .filter(|&i| self.handlers[h].fields[i].ty == f)
            .collect();
        let i = self.pick_idx(ids.len())?;
        let fd = &self.handlers[h].fields[ids[i]];
        Some((fd.name.clone(), fd.mutable))
    }

    /// A field of `R` of type `t`.
    fn rec_field(&mut self, t: T) -> Option<String> {
        let fs: Vec<String> = (self.rec.as_ref()?.fields.iter())
            .filter(|f| f.1 == t)
            .map(|f| f.0.clone())
            .collect();
        let i = self.pick_idx(fs.len())?;
        Some(fs[i].clone())
    }

    /// A live box local holding `inner`, on the heap (`Box[_]`) or in a live owner's region,
    /// below `floor`, not lent exclusively (`free`: not lent at all).
    fn box_of(&mut self, inner: T, floor: usize, free: bool) -> Option<usize> {
        let ids: Vec<usize> = (0..self.locals.len().min(floor))
            .filter(|&i| {
                let l = &self.locals[i];
                matches!(l.ty, T::Boxed(t) | T::RBox(t, _) if *t == inner)
                    && !l.gone
                    && l.excl == 0
                    && (!free || l.shared == 0)
                    && self.live(l.ty)
            })
            .collect();
        let i = self.pick_idx(ids.len())?;
        Some(ids[i])
    }

    /// A live `Ref` local to `inner` (in any region, `_` included).
    fn ref_of(&mut self, inner: T) -> Option<usize> {
        let ids: Vec<usize> = (0..self.locals.len())
            .filter(|&i| {
                let l = &self.locals[i];
                matches!(l.ty, T::RRef(t, _) if *t == inner)
                    && !l.gone
                    && l.excl == 0
                    && self.live(l.ty)
            })
            .collect();
        let i = self.pick_idx(ids.len())?;
        Some(ids[i])
    }

    /// A field place of type `t` of a live `R` local below `floor`: `x.f`, or through a borrow
    /// of `x` (`b.f`, `(*b).f`), with the statement binding `b` (empty for `x.f`); or of a live
    /// `Box[_] R` (or `Box[o] R`) local `x`: `x.f`, `(*x).f`, or `b.f` after `let b = &*x;`.
    /// Also the local.
    fn rec_place(&mut self, t: T, floor: usize) -> Option<(String, String, usize)> {
        let f = self.rec_field(t)?;
        let boxed = (self.boxes || self.owners) && self.rng.chance(0.5);
        if boxed && let Some(i) = self.box_of(T::Rec, floor, false) {
            let x = self.locals[i].name.clone();
            return Some(match self.rng.weighted(&[4, 2, 1]) {
                0 => (format!("{x}.{f}"), String::new(), i),
                1 => (format!("(*{x}).{f}"), String::new(), i),
                _ => {
                    let b = self.fresh("b");
                    (format!("{b}.{f}"), format!("let {b} = &*{x};"), i)
                }
            });
        }
        let i = self.local_below(T::Rec, floor)?;
        let x = self.locals[i].name.clone();
        Some(match self.rng.weighted(&[4, 2, 1]) {
            0 => (format!("{x}.{f}"), String::new(), i),
            k => {
                let b = self.fresh("b");
                let p = if k == 1 {
                    format!("{b}.{f}")
                } else {
                    format!("(*{b}).{f}")
                };
                (p, format!("let {b} = &{x};"), i)
            }
        })
    }

    /// `e` after the statement `pre` binding what it reads through, as a block.
    fn after(pre: String, e: String) -> String {
        if pre.is_empty() {
            e
        } else {
            format!("{{ {pre} {e} }}")
        }
    }

    /// An `Int` field read: of a place (copied out), or of a temporary (`(R { … }).f`, whose
    /// other fields are dropped: rarely where `R` is linear or has glue, R-Linear and
    /// W-ExplicitDrop).
    fn field_int(&mut self, d: u32) -> Option<String> {
        let consuming =
            (self.rec.as_ref()).is_some_and(|r| r.destr == "linear" || r.glue.is_some());
        if self.rng.chance(if consuming { 0.1 } else { 0.25 }) {
            let f = self.rec_field(T::Int)?;
            return Some(format!("({}).{f}", self.rec_lit(d.saturating_sub(1))));
        }
        let (p, pre, _) = self.rec_place(T::Int, usize::MAX)?;
        Some(Self::after(pre, p))
    }

    /// A write of a field of an `R` local or through a `Box[_] R` (or `Box[o] R`) local (`x.f`,
    /// `(*x).f`), now and then through a shared borrow (W-Type); rarely a whole box's
    /// `*x = R { … }` (W-Type); or through a `Ref[o] R` (`r.f = v`), rarely of a borrow
    /// (R-Store).
    fn field_write(&mut self, d: u32) -> Option<String> {
        let t = [T::Int, T::Bool, T::Ref][self.rng.below(3)];
        let f = self.rec_field(t)?;
        if self.owners
            && let Some(i) = self.ref_of(T::Rec)
            && self.rng.chance(0.6)
            && (t != T::Ref || self.rng.chance(0.1))
        {
            let r = self.locals[i].name.clone();
            let v = match t {
                T::Int => self.int(d),
                T::Bool => self.boolean(d),
                _ => self.reference(d),
            };
            return Some(format!("{r}.{f} = {v}"));
        }
        let boxed = (self.boxes || self.owners) && self.rng.chance(0.4);
        let bi = if boxed {
            self.box_of(T::Rec, usize::MAX, false)
        } else {
            None
        };
        let i = match bi {
            Some(i) => i,
            None => self.local(T::Rec)?,
        };
        let x = self.locals[i].name.clone();
        let mark = self.lends.len();
        if bi.is_some() && self.rng.chance(0.04) {
            let v = self.rec_lit(d);
            self.hold_since(mark, i);
            return Some(format!("*{x} = {v}"));
        }
        let v = match t {
            T::Int => self.int(d),
            T::Bool => self.boolean(d),
            _ => self.reference(d),
        };
        // The stored borrow lends for as long as `x` lives.
        self.hold_since(mark, i);
        let deref = if bi.is_some() { "*" } else { "" };
        Some(if self.rng.chance(0.1) {
            let b = self.fresh("b");
            format!("{{ let {b} = &{deref}{x}; {b}.{f} = {v} }}")
        } else if bi.is_some() && self.rng.chance(0.3) {
            format!("(*{x}).{f} = {v}")
        } else {
            format!("{x}.{f} = {v}")
        })
    }

    /// `R`'s glue: it reads its copy fields through `self.f`, borrows one, consumes its `S`
    /// fields (a linear one mostly, else R-Linear clause 5), and may perform on its capability.
    fn rec_glue(&mut self) -> String {
        let fields = self
            .rec
            .as_ref()
            .map(|r| r.fields.clone())
            .unwrap_or_default();
        let strukt = self.strukt;
        let mut out = Vec::new();
        for (f, t) in fields {
            match t {
                T::Int if self.rng.chance(0.4) => {
                    let z = self.fresh("z");
                    if self.rng.chance(0.5) {
                        out.push(format!("let {z} = self.{f} +% 1;"));
                    } else {
                        out.push(format!("let {z} = &self.{f};"));
                    }
                }
                T::Bool if self.rng.chance(0.3) => {
                    out.push(format!("if self.{f} {{ event(\"g{f}\") }} else {{ () }};"));
                }
                T::Ref if self.rng.chance(0.3) => {
                    let z = self.fresh("z");
                    out.push(format!("let {z} = *self.{f};"));
                }
                T::Strukt => match strukt {
                    Some(("linear", _)) if self.rng.chance(0.9) => {
                        out.push(format!("discard self.{f};"));
                    }
                    Some(("forget", _)) if self.rng.chance(0.3) => {
                        out.push(format!("forget self.{f};"));
                    }
                    Some(("destruct", g)) if self.rng.chance(0.4) => {
                        match g.and_then(|e| self.cap_of(e)) {
                            Some(c) => out.push(format!("destroy[{c}] self.{f};")),
                            None => out.push(format!("destroy self.{f};")),
                        }
                    }
                    _ => {}
                },
                _ => {}
            }
        }
        let u = self
            .perform(T::Unit, 1)
            .unwrap_or_else(|| "event(\"dropR\")".into());
        out.push(u);
        format!("{{ {} }}", out.join(" "))
    }

    // ---------------------------------------------------------------- expressions

    fn spend(&mut self) -> bool {
        if self.budget == 0 {
            return false;
        }
        self.budget -= 1;
        true
    }

    fn expr(&mut self, t: T, d: u32) -> String {
        match t {
            // An assignment is a statement: where a `Unit` value is wanted, an op or call.
            T::Unit => match self.rng.below(3) {
                0 => self.perform(T::Unit, d),
                1 => self.call(T::Unit, d),
                _ => None,
            }
            .unwrap_or_else(|| format!("event(\"{}\")", self.fresh("e"))),
            T::Int => self.int(d),
            T::Bool => self.boolean(d),
            T::Str => format!("\"{}\"", self.fresh("m")),
            T::Ref => self.reference(d),
            T::MutRef => self.mutref(d),
            T::Enum => self.variant(d),
            T::Strukt => "S {}".into(),
            T::Rec => self.rec_lit(d),
            T::Never => self.int(d),
            T::Boxed(t) => self.box_value(*t, d),
            T::RBox(t, r) => self.rbox_value(*t, r, d),
            T::RRef(t, r) => self.rref_value(*t, r, d),
            // Never asked: no signature names an owner.
            T::Owner(_) => "()".into(),
            // Never asked: a generic call's arguments come from `garg`, as these would.
            T::Param(_) | T::ParamRef(_) | T::ParamMut(_) => {
                (self.garg(Arg::Val(t), d)).unwrap_or_else(|| "()".into())
            }
        }
    }

    /// A `Box[_] t` value: a box local moved (`box_local`), `new[c]` on an `Alloc` in scope
    /// (rarely on a `Free`, W-Cap), or a call returning one, else a box local or `new` where
    /// one can be had; with none of them, `new` on whatever capability is in scope (W-Cap,
    /// W-Name), which `box_args` makes rare.
    fn box_value(&mut self, t: T, d: u32) -> String {
        let bt = Self::boxed(t);
        for _ in 0..4 {
            let got = match self.rng.weighted(&[3, 5, if d > 0 { 2 } else { 0 }]) {
                0 => self.box_local(bt).map(|i| self.read(i)),
                1 => self.new_box(t, d),
                _ => self.call(bt, d),
            };
            if let Some(g) = got {
                return g;
            }
        }
        if let Some(i) = self.box_local(bt) {
            return self.read(i);
        }
        if let Some(g) = self.new_box(t, d) {
            return g;
        }
        let c = self
            .caps
            .first()
            .map_or_else(|| "al".into(), |c| c.0.clone());
        format!("new[{c}] {}", self.box_lit(t, d))
    }

    /// A `Box[o] t` value in region `r`: a box local of it moved, `new[o.alloc] …` inside the
    /// innermost activation `with o` (`region_alloc`), or a call instantiating its `_` at `r`;
    /// else `new[o.alloc] …` all the same (R-Owner), which `box_args` makes rare.
    fn rbox_value(&mut self, t: T, r: u16, d: u32) -> String {
        let bt = T::RBox(Self::stat(t), r);
        for _ in 0..4 {
            let got = match self.rng.weighted(&[3, 5, if d > 0 { 2 } else { 0 }]) {
                0 => self.box_local(bt).map(|i| self.read(i)),
                1 => (self.region_alloc(r)).map(|c| format!("new[{c}] {}", self.box_lit(t, d))),
                _ => self.call(bt, d),
            };
            if let Some(g) = got {
                return g;
            }
        }
        if let Some(i) = self.box_local(bt) {
            return self.read(i);
        }
        let c = self.region_cap(r, true);
        format!("new[{c}] {}", self.box_lit(t, d))
    }

    /// A `Ref[o] t` value into region `r`: a `Ref` local copied, `alloc_ref(o, v)` while its
    /// owner lives, or a call instantiating its `_` at `r`; else `alloc_ref(o, v)` of a
    /// released owner (R-Owner), or for `_` a plain `t` (W-Type), which `box_args` makes rare.
    fn rref_value(&mut self, t: T, r: u16, d: u32) -> String {
        let rt = T::RRef(Self::stat(t), r);
        let owned = r != AMB;
        for _ in 0..4 {
            let got = match (self.rng).weighted(&[4, if owned { 3 } else { 0 }, u32::from(d > 0)]) {
                0 => self.local(rt).map(|i| self.read(i)),
                1 => self.owner(r).map(|_| {
                    let v = self.expr(t, d.saturating_sub(1));
                    format!("alloc_ref({}, {v})", self.region(r))
                }),
                _ => self.call(rt, d),
            };
            if let Some(g) = got {
                return g;
            }
        }
        let v = self.expr(t, d.saturating_sub(1));
        if owned {
            format!("alloc_ref({}, {v})", self.region(r))
        } else {
            v
        }
    }

    /// `new[c] …` of a `t`, `c` an `Alloc` in scope, now and then a `Free` (W-Cap).
    fn new_box(&mut self, t: T, d: u32) -> Option<String> {
        let fr = if self.rng.chance(0.01) {
            self.cap_of(FREE)
        } else {
            None
        };
        let c = fr.or_else(|| self.cap_of(ALLOC))?;
        Some(format!("new[{c}] {}", self.box_lit(t, d)))
    }

    /// What `new` allocates: `R { … }`, `S {}` or a variant.
    fn box_lit(&mut self, t: T, d: u32) -> String {
        match t {
            T::Rec => self.rec_lit(d),
            T::Enum => self.variant(d),
            _ => "S {}".into(),
        }
    }

    /// A live box local of type `bt` not lent, nor the one a body returns: one to move or
    /// consume.
    fn box_local(&mut self, bt: T) -> Option<usize> {
        let kept = self.keep.map(|i| self.locals[i].name.clone());
        let free = move |l: &Local| l.excl == 0 && l.shared == 0 && Some(&l.name) != kept.as_ref();
        self.pick_local(bt, usize::MAX, free)
    }

    /// Whether a `Box[_] t` can be had here without the fallback (`box_value`).
    fn box_source(&self, t: T) -> bool {
        let bt = Self::boxed(t);
        self.caps.iter().any(|c| c.1 == ALLOC)
            || (self.locals.iter().enumerate()).any(|(i, l)| {
                l.ty == bt && !l.gone && l.excl == 0 && l.shared == 0 && self.keep != Some(i)
            })
    }

    /// Whether each box or `Ref` of `params` can be had (`arg_source`), or now and then not.
    fn box_args(&mut self, params: &[T]) -> bool {
        params.iter().all(|&p| self.arg_source(p)) || self.rng.chance(0.03)
    }

    /// Whether a `p` can be had without the fallback (`box_value`, `rbox_value`,
    /// `rref_value`): a local, or for a box in region `r` its innermost activation, for a
    /// `Ref` into `r` its live owner.
    fn arg_source(&self, p: T) -> bool {
        let local = |ok: &dyn Fn(&Local) -> bool| {
            (self.locals.iter().enumerate())
                .any(|(i, l)| l.ty == p && !l.gone && self.keep != Some(i) && ok(l))
        };
        match p {
            T::Boxed(t) => self.box_source(*t),
            T::RBox(_, r) => {
                (self.active.last() == Some(&r) && self.owner(r).is_some())
                    || (self.live(p) && local(&|l| l.excl == 0 && l.shared == 0))
            }
            T::RRef(_, r) => {
                (r != AMB && self.owner(r).is_some()) || (self.live(p) && local(&|l| l.excl == 0))
            }
            _ => true,
        }
    }

    fn args(&mut self, ts: &[T], d: u32) -> String {
        let v: Vec<String> = ts
            .iter()
            .map(|&t| self.expr(t, d.saturating_sub(1)))
            .collect();
        v.join(", ")
    }

    /// Whether an `&mut Int` may be written for each of `params` without the fallback borrow
    /// of a block's own local (R-Escape), which is written only now and then.
    fn mutref_args(&mut self, params: &[T]) -> bool {
        !params.contains(&T::MutRef) || self.can_mutref() || self.rng.chance(0.05)
    }

    /// Whether there is something an `&mut Int` here may borrow (`mutref`).
    fn can_mutref(&self) -> bool {
        let free = |i: usize, t: T| {
            let l = &self.locals[i];
            l.ty == t && !l.gone && l.excl == 0 && l.shared == 0
        };
        (0..self.locals.len().min(self.floors.0)).any(|i| free(i, T::Int))
            || (0..self.locals.len().min(self.floors.1)).any(|i| free(i, T::MutRef))
    }

    /// A perform of an op returning `t` (or `!`, rarely) on a capability in scope.
    fn perform(&mut self, t: T, d: u32) -> Option<String> {
        // Arguments nest expressions: none at depth 0.
        if d == 0 {
            return None;
        }
        let mut cands = Vec::new();
        for (ci, (_, e)) in self.caps.iter().enumerate() {
            for (oi, op) in self.effects[*e].ops.iter().enumerate() {
                if op.ret == t || (op.ret == T::Never && t != T::Unit) {
                    cands.push((ci, oi));
                }
            }
        }
        let i = self.pick_idx(cands.len())?;
        let (ci, oi) = cands[i];
        if self.effects[self.caps[ci].1].ops[oi].ret == T::Never && !self.rng.chance(0.3) {
            return None;
        }
        self.perform_on(ci, oi, d)
    }

    /// A perform of op `oi` on capability `ci` in scope; `None` where an argument cannot be had.
    fn perform_on(&mut self, ci: usize, oi: usize, d: u32) -> Option<String> {
        let (c, e) = self.caps[ci].clone();
        let params = self.effects[e].ops[oi].params.clone();
        if !self.mutref_args(&params) || !self.box_args(&params) {
            return None;
        }
        let name = self.effects[e].ops[oi].name.clone();
        let args = self.args(&params, d);
        Some(format!("{c}.{name}({args})"))
    }

    /// A call of a function returning `t` whose capabilities are in scope. A callee naming its
    /// `_` (`ambient`) is now and then instantiated at a live owner's region (R-Home clause 4):
    /// its `Alloc`s given `o.alloc` (inside the innermost activation `with o`, but now and then:
    /// R-Owner), its `Free`s `o.free`, its box and `Ref` parameters values in the region.
    fn call(&mut self, t: T, d: u32) -> Option<String> {
        let want = std::mem::take(&mut self.want_region);
        if d == 0 {
            return None;
        }
        let regions: Vec<u16> = (self.live_owners().into_iter())
            .filter_map(|i| match self.locals[i].ty {
                T::Owner(r) => Some(r),
                _ => None,
            })
            .collect();
        let at =
            |g: &Self, f: usize, r: u16| g.ambient(f) && Self::at(g.funcs[f].ret, Some(r)) == t;
        // A handler's clauses and `finally` install only handlers below it, through calls too:
        // no run recurses without end, which the model explores without a depth limit.
        let mut cands: Vec<usize> = (0..self.callable)
            .filter(|&f| self.funcs[f].tps.is_empty())
            .filter(|&f| self.funcs[f].ret == t || regions.iter().any(|&r| at(self, f, r)))
            .filter(|&f| self.handler.is_none_or(|h| self.funcs[f].reach <= h))
            .collect();
        if want && cands.iter().any(|&f| self.ambient(f)) {
            cands.retain(|&f| self.ambient(f));
        }
        let i = self.pick_idx(cands.len())?;
        let f = cands[i];
        let mut rgs: Vec<(Option<u16>, u32)> = Vec::new();
        if self.funcs[f].ret == t {
            // An activation's own call mostly takes the region (`activation`).
            rgs.push((None, if want { 2 } else { 20 }));
        }
        let alloc = self.funcs[f].caps.iter().any(|c| c.1 == ALLOC);
        for &r in &regions {
            if at(self, f, r) {
                let inactive = alloc && self.active.last() != Some(&r);
                rgs.push((Some(r), if inactive { 1 } else { 20 }));
            }
        }
        // A callee taking an `Alloc` only outside the region's activation: rarely (R-Owner).
        let rg = match rgs.as_slice() {
            [(_, 1)] if !self.rng.chance(0.05) => return None,
            [(rg, _)] => *rg,
            _ => {
                let w: Vec<u32> = rgs.iter().map(|x| x.1).collect();
                rgs[self.rng.weighted(&w)].0
            }
        };
        let params: Vec<T> = (self.funcs[f].params.iter())
            .map(|p| Self::at(p.1, rg))
            .collect();
        if !self.mutref_args(&params) || !self.box_args(&params) {
            return None;
        }
        let mut caps = Vec::new();
        for j in 0..self.funcs[f].caps.len() {
            caps.push(match (rg, self.funcs[f].caps[j].1) {
                (Some(r), ALLOC) => self.region_cap(r, true),
                (Some(r), FREE) => self.region_cap(r, false),
                (_, e) => self.cap_of(e)?,
            });
        }
        self.reach = self.reach.max(self.funcs[f].reach);
        let args = self.args(&params, d);
        let name = &self.funcs[f].name;
        Some(if caps.is_empty() {
            format!("{name}({args})")
        } else {
            format!("{name}[{}]({args})", caps.join(", "))
        })
    }

    /// Whether function `f` names its `_`: an `Alloc` or `Free`, or a box or `Ref` in its
    /// signature, which a call instantiates (R-Home clause 4).
    fn ambient(&self, f: usize) -> bool {
        let fd = &self.funcs[f];
        let named = |t: &T| matches!(t, T::Boxed(_) | T::RRef(..));
        fd.caps.iter().any(|c| matches!(c.1, ALLOC | FREE))
            || named(&fd.ret)
            || fd.params.iter().any(|p| named(&p.1))
    }

    /// Type `t` of a callee's signature with its `_` at region `rg` (`None`: the caller's own).
    fn at(t: T, rg: Option<u16>) -> T {
        match (t, rg) {
            (T::Boxed(x), Some(r)) => T::RBox(x, r),
            (T::RRef(x, AMB), Some(r)) => T::RRef(x, r),
            _ => t,
        }
    }

    /// A generic call statement: `let x = f<τ̄>[…](…);`, or the call alone of a `Unit` result.
    /// The capabilities of effects the callee takes but nothing here supplies come from `with`s
    /// of their handlers around it, inside which a value it returns is consumed.
    fn gcall_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        let cands: Vec<usize> = (0..self.callable)
            .filter(|&f| !self.funcs[f].tps.is_empty())
            .filter(|&f| self.handler.is_none_or(|h| self.funcs[f].reach <= h))
            .collect();
        let ncaps = self.caps.len();
        let mut heads = Vec::new();
        // Mostly one taking the scheduling handler's effect, where there is one.
        let takes = |g: &Self, f: usize| {
            (g.sched_glue).is_some_and(|(e, _)| g.funcs[f].caps.iter().any(|c| c.1 == e))
        };
        let theirs: Vec<usize> = cands.iter().copied().filter(|&f| takes(self, f)).collect();
        let f = if !theirs.is_empty() && self.rng.chance(0.7) {
            Some(theirs[self.rng.below(theirs.len())])
        } else {
            self.pick_idx(cands.len()).map(|j| cands[j])
        };
        let effs: Vec<usize> = f.map_or(Vec::new(), |f| {
            self.funcs[f].caps.iter().map(|c| c.1).collect()
        });
        for e in effs {
            if self.caps.iter().any(|c| c.1 == e) {
                continue;
            }
            let hs: Vec<usize> = (0..self.handlers.len())
                .filter(|&h| self.handlers[h].effect == e)
                .filter(|&h| self.handler.is_none_or(|me| h < me))
                .collect();
            // Mostly, where there is one, a handler whose clause schedules with no S edge
            // (`declare_sched_handler`): a pool decision 2863's view reads.
            let scheds: Vec<usize> = (hs.iter().copied())
                .filter(|&h| self.handlers[h].schedules.is_some())
                .collect();
            let h = if !scheds.is_empty() && self.rng.chance(0.6) {
                Some(scheds[self.rng.below(scheds.len())])
            } else {
                self.pick_idx(hs.len()).map(|j| hs[j])
            };
            let Some(h) = h else {
                break;
            };
            let Some((w, head)) = self.with_head(h) else {
                break;
            };
            self.caps.push((w.clone(), e));
            heads.push((w, head));
        }
        if !heads.is_empty() {
            self.push_scope();
        }
        let mut inner = Vec::new();
        match f.and_then(|f| self.gcall(f, d, &mut inner)) {
            Some((c, T::Unit)) => inner.push(format!("{c};")),
            Some((c, t)) => {
                let x = self.declare(t);
                inner.push(format!("let {x} = {c};"));
            }
            None => inner.push(format!("event(\"{}\");", self.fresh("e"))),
        }
        if heads.is_empty() {
            out.extend(inner);
            return;
        }
        self.pop_scope(&mut inner);
        self.caps.truncate(ncaps);
        let mut s = format!("{{ {} {} }}", inner.join(" "), self.rng.below(10));
        for (w, head) in heads.iter().rev() {
            s = format!("{{ with {w} = {head} {s} }}");
        }
        let z = self.fresh("z");
        out.push(format!("let {z} = {s};"));
    }

    /// A call `f<τ̄>[caps](args)` of generic function `f` (R-TypeBound clauses 4–7) and its
    /// result type: each `τ` from `targ`; for a `drops` bound given the caller's own type
    /// parameter, mostly the capabilities that parameter's `drops` names (clause 6); each
    /// argument from `garg`, borrows of a `τ` no local has from a `let` written to `pre`.
    /// `None`, with no argument consumed, where an argument has no value.
    fn gcall(&mut self, f: usize, d: u32, pre: &mut Vec<String>) -> Option<(String, T)> {
        if d == 0 {
            return None;
        }
        let tps = self.funcs[f].tps.clone();
        let fcaps = self.funcs[f].caps.clone();
        // A box meets a bound only where the body destroys no value of it (the heap's `free`
        // is no `drops` here): the value it returns, or none passed.
        let keeps: Vec<bool> = (0..tps.len() as u8)
            .map(|k| {
                let ps = &self.funcs[f].params;
                self.funcs[f].ret == T::Param(k) || ps.iter().all(|p| p.1 != T::Param(k))
            })
            .collect();
        let targs: Vec<T> = (tps.iter().zip(keeps))
            .map(|(b, keeps)| self.targ(b, &fcaps, keeps))
            .collect();
        let mut caps = Vec::new();
        for (j, &(_, e)) in fcaps.iter().enumerate() {
            let owned: Vec<String> = (tps.iter().zip(&targs))
                .filter(|(b, _)| b.drops.as_ref().is_some_and(|ds| ds.contains(&j)))
                .filter_map(|(_, t)| match t {
                    T::Param(m) => self.tps[usize::from(*m)].drops.clone(),
                    _ => None,
                })
                .flatten()
                .filter(|&o| self.gcaps[o].1 == e)
                .map(|o| self.gcaps[o].0.clone())
                .collect();
            caps.push(if !owned.is_empty() && self.rng.chance(0.9) {
                owned[self.rng.below(owned.len())].clone()
            } else {
                self.cap_of(e)?
            });
        }
        let params: Vec<T> = self.funcs[f].params.iter().map(|p| p.1).collect();
        for &p in &params {
            let (t, excl) = match p {
                T::ParamRef(k) => (targs[usize::from(k)], false),
                T::ParamMut(k) => (targs[usize::from(k)], true),
                _ => continue,
            };
            let has = match t {
                T::Param(_) => true,
                T::Int if !excl => true,
                T::Int => self.can_mutref(),
                t => (self.locals.iter())
                    .any(|l| l.ty == t && !l.gone && l.excl == 0 && (!excl || l.shared == 0)),
            };
            if !has {
                let v = self.expr(t, 0);
                let y = self.declare(t);
                pre.push(format!("let {y} = {v};"));
            }
        }
        let (locals, lends) = (self.locals.clone(), self.lends.len());
        let mut args = Vec::new();
        for t in params {
            let a = match t {
                T::Param(k) => Arg::Val(targs[usize::from(k)]),
                T::ParamRef(k) => Arg::Shr(targs[usize::from(k)]),
                T::ParamMut(k) => Arg::Mut(targs[usize::from(k)]),
                t => Arg::Val(t),
            };
            let Some(s) = self.garg(a, d) else {
                self.locals = locals;
                self.lends.truncate(lends);
                return None;
            };
            args.push(s);
        }
        self.reach = self.reach.max(self.funcs[f].reach);
        let ret = match self.funcs[f].ret {
            T::Param(k) => targs[usize::from(k)],
            t => t,
        };
        let ts: Vec<String> = targs.iter().map(|&t| self.ty(t)).collect();
        let mut s = format!("{}<{}>", self.funcs[f].name, ts.join(", "));
        if !caps.is_empty() {
            s = format!("{s}[{}]", caps.join(", "));
        }
        Some((format!("{s}({})", args.join(", ")), ret))
    }

    /// A type argument for a parameter bounded `b` of a callee with capabilities `fcaps`: a
    /// fragment type or the caller's own type parameter, mostly one meeting the bound (its
    /// kind, `copy`, `portable`, and its glue's effects among those of the capabilities its
    /// `drops` names, none for an unwritten one), now and then any (R-TypeBound, R-DropRow).
    /// A box (where one can be had) meets it only where the callee `keeps` its values: a
    /// box's `destroy` frees the heap, which no `drops` here names (R-TypeBound).
    fn targ(&mut self, b: &Bound, fcaps: &Caps, keeps: bool) -> T {
        let mut cands = vec![T::Int, T::Bool, T::Str, T::Unit, T::Ref, T::MutRef];
        if !self.variants.is_empty() {
            cands.push(T::Enum);
        }
        if self.strukt.is_some() {
            cands.push(T::Strukt);
        }
        if self.rec.is_some() {
            cands.push(T::Rec);
        }
        if self.boxes {
            let inner: Vec<T> = (cands.iter().copied())
                .filter(|&t| matches!(t, T::Enum | T::Strukt | T::Rec) && self.box_source(t))
                .collect();
            cands.extend(inner.into_iter().map(Self::boxed));
        }
        cands.extend((0..self.tps.len() as u8).map(T::Param));
        let pool: Vec<usize> = b.drops.iter().flatten().map(|&j| fcaps[j].1).collect();
        let ok: Vec<T> = (cands.iter().copied())
            .filter(|&t| {
                let (rank, copy, portable, effs) = self.facts(t);
                rank <= b.rank()
                    && (copy || !b.copy)
                    && (portable || !b.portable)
                    && effs.iter().all(|e| pool.contains(e))
                    && (!matches!(t, T::Boxed(_)) || keeps)
            })
            .collect();
        // The struct, mostly, where its glue suspends on the scheduling handler's effect and the
        // pool has it (decision 2863's view).
        if let Some((e, _)) = self.sched_glue
            && pool.contains(&e)
            && ok.contains(&T::Strukt)
            && self.strukt.is_some_and(|s| s.1 == Some(e))
            && self.rng.chance(0.5)
        {
            return T::Strukt;
        }
        let from = if !ok.is_empty() && self.rng.chance(0.92) {
            ok
        } else {
            cands
        };
        let w: Vec<u32> = (from.iter())
            .map(|t| match t {
                T::Strukt | T::Rec | T::Param(_) => 4,
                T::Enum | T::Int | T::Boxed(_) => 2,
                _ => 1,
            })
            .collect();
        from[self.rng.weighted(&w)]
    }

    /// An argument of a generic callee: a value (a live local of a type parameter, moved or
    /// copied; of a struct, or a fresh one), an `&` borrow of a local, an `&mut` borrow of
    /// one not lent, or an `&U` or `&mut U` local passed on (an `&mut` moved or reborrowed).
    /// `None` where no local is there; the one a generic body returns is left alone.
    fn garg(&mut self, a: Arg, d: u32) -> Option<String> {
        let d = d.saturating_sub(1);
        let a = match a {
            Arg::Val(T::Ref) => Arg::Shr(T::Int),
            Arg::Val(T::MutRef) => Arg::Mut(T::Int),
            Arg::Val(T::ParamRef(k)) => Arg::Shr(T::Param(k)),
            Arg::Val(T::ParamMut(k)) => Arg::Mut(T::Param(k)),
            a => a,
        };
        let kept = self.keep.map(|i| self.locals[i].name.clone());
        let mine = move |l: &Local| Some(&l.name) != kept.as_ref();
        match a {
            Arg::Val(t @ (T::Param(_) | T::Strukt | T::Rec)) => {
                let fresh = matches!(t, T::Strukt | T::Rec) && self.rng.chance(0.5);
                let free = |l: &Local| l.excl == 0 && l.shared == 0 && mine(l);
                match self.pick_local(t, usize::MAX, free) {
                    Some(i) if !fresh => Some(self.read(i)),
                    _ => (!matches!(t, T::Param(_))).then(|| self.expr(t, d)),
                }
            }
            Arg::Val(t) => Some(self.expr(t, d)),
            Arg::Shr(T::Int) => Some(self.reference(d)),
            Arg::Shr(t) => {
                if let T::Param(k) = t
                    && self.rng.chance(0.4)
                    && let Some(i) = self.local(T::ParamRef(k))
                {
                    return Some(self.read(i));
                }
                let i = self.pick_local(t, usize::MAX, |l| l.excl == 0 && mine(l))?;
                self.lend(i, false);
                Some(format!("&{}", self.locals[i].name))
            }
            Arg::Mut(T::Int) => {
                (self.can_mutref() || self.rng.chance(0.05)).then(|| self.mutref(d))
            }
            Arg::Mut(t) => {
                if let T::Param(k) = t
                    && self.rng.chance(0.5)
                    && let Some(i) = self.free_below(T::ParamMut(k), usize::MAX)
                {
                    if self.rng.chance(0.5) {
                        return Some(self.read(i));
                    }
                    self.lend(i, true);
                    return Some(format!("&mut *{}", self.locals[i].name));
                }
                let free = |l: &Local| l.excl == 0 && l.shared == 0 && mine(l);
                let i = self.pick_local(t, usize::MAX, free)?;
                self.lend(i, true);
                Some(format!("&mut {}", self.locals[i].name))
            }
        }
    }

    fn int(&mut self, d: u32) -> String {
        let deep = d > 0 && self.spend();
        for _ in 0..4 {
            // Each arm nests an `Int`: `if`, `with`, `match` and blocks only while deep.
            let nest = |w: u32| if deep { w } else { 0 };
            let w = [
                3,
                4,
                3,
                nest(2),
                nest(2),
                3,
                2,
                nest(2),
                nest(2),
                2,
                nest(1),
                2,
                3,
                if self.owners { 3 } else { 0 },
            ];
            let got = match self.rng.weighted(&w) {
                0 => Some(format!("{}", self.rng.below(10))),
                1 => self.local(T::Int).map(|i| self.read(i)),
                2 => self.local(T::Ref).map(|i| format!("*{}", self.read(i))),
                3 => Some(format!("{} +% {}", self.int(d - 1), self.int(d - 1))),
                4 => Some(format!(
                    "if {} {{ {} }} else {{ {} }}",
                    self.boolean(d - 1),
                    self.int(d - 1),
                    self.int(d - 1)
                )),
                5 => self.perform(T::Int, d),
                6 => self.call(T::Int, d),
                7 => self.with(d - 1),
                8 => self.matching(d, false),
                9 => self
                    .self_field(FieldTy::Int)
                    .map(|(f, _)| format!("self.{f}")),
                10 => Some(self.block(T::Int, d - 1)),
                11 => self.field_int(d),
                // A read through an `&mut`, which leaves it.
                12 => self
                    .local(T::MutRef)
                    .map(|i| format!("*{}", self.locals[i].name)),
                _ => self.ref_read(),
            };
            if let Some(g) = got {
                return g;
            }
        }
        format!("{}", self.rng.below(10))
    }

    /// An `Int` read through a `Ref` (S6 R5): `*r` of a `Ref[o] Int`, `r.f` or `(*r).f` of a
    /// `Ref[o] R`.
    fn ref_read(&mut self) -> Option<String> {
        let t = if self.rng.chance(0.5) { T::Int } else { T::Rec };
        let i = self.ref_of(t)?;
        let r = self.locals[i].name.clone();
        if t == T::Int {
            return Some(format!("*{r}"));
        }
        let f = self.rec_field(T::Int)?;
        Some(if self.rng.chance(0.2) {
            format!("(*{r}).{f}")
        } else {
            format!("{r}.{f}")
        })
    }

    fn reference(&mut self, d: u32) -> String {
        for _ in 0..8 {
            let nest = if d > 0 { 1 } else { 0 };
            // No `&*r` in a deref-only program: its only `&mut` locals are `match &mut` binders.
            let reborrow = if self.deref { 0 } else { 2 };
            let got = match self.rng.weighted(&[4, 3, 2, 2, 2, nest, 1, 2, 2, reborrow]) {
                0 => (self.local_below(T::Int, self.floors.0)).map(|i| {
                    self.lend(i, false);
                    format!("&{}", self.locals[i].name)
                }),
                1 => self
                    .local_below(T::Ref, self.floors.1)
                    .map(|i| self.read(i)),
                2 => self
                    .self_field(FieldTy::Int)
                    .map(|(f, _)| format!("&self.{f}")),
                3 => self.perform(T::Ref, d),
                4 => self.call(T::Ref, d),
                5 => Some(format!(
                    "if {} {{ {} }} else {{ {} }}",
                    self.boolean(d - 1),
                    self.reference(d - 1),
                    self.reference(d - 1)
                )),
                6 => self
                    .self_field(FieldTy::Ref)
                    .map(|(f, _)| format!("self.{f}")),
                // `&x.f`, of a local the value may borrow (a box lent while it lives).
                7 => (self.rec_place(T::Int, self.floors.0)).map(|(p, pre, i)| {
                    if matches!(self.locals[i].ty, T::Boxed(_) | T::RBox(..)) {
                        self.lend(i, false);
                    }
                    Self::after(pre, format!("&{p}"))
                }),
                // A borrow stored in a field.
                8 => self
                    .rec_place(T::Ref, self.floors.1)
                    .map(|(p, pre, _)| Self::after(pre, p)),
                // A shared reborrow through an `&mut` the value may borrow.
                _ => self.local_below(T::MutRef, self.floors.1).map(|i| {
                    self.lend(i, false);
                    format!("&*{}", self.locals[i].name)
                }),
            };
            if let Some(g) = got {
                return g;
            }
        }
        if let Some(i) = self.local_below(T::Ref, self.floors.1) {
            return self.read(i);
        }
        if let Some(i) = self.local_below(T::Int, self.floors.0) {
            self.lend(i, false);
            return format!("&{}", self.locals[i].name);
        }
        // A borrow of a fresh block's local: what `R-Escape` judges.
        let x = self.fresh("t");
        format!("{{ let {x} = {}; &{x} }}", self.rng.below(10))
    }

    /// An `&mut Int`: `&mut x` of an `Int` local, a move or reborrow `&mut *r` of an `&mut`
    /// local, a call, or a choice between two; each lends what it borrows exclusively. A borrow
    /// lent, or an `&mut` lent or reborrowed, is not borrowed again (R-Loan) until the loan
    /// ends (`stmt`, `pop_scope`).
    fn mutref(&mut self, d: u32) -> String {
        for _ in 0..8 {
            let got = match self.rng.weighted(&[4, 2, 3, 2, if d > 0 { 1 } else { 0 }]) {
                0 => self.free_below(T::Int, self.floors.0).map(|i| {
                    self.lend(i, true);
                    format!("&mut {}", self.locals[i].name)
                }),
                1 => self
                    .free_below(T::MutRef, self.floors.1)
                    .map(|i| self.read(i)),
                2 => self.free_below(T::MutRef, self.floors.1).map(|i| {
                    self.lend(i, true);
                    format!("&mut *{}", self.locals[i].name)
                }),
                3 => self.call(T::MutRef, d),
                _ => {
                    let c = self.boolean(d - 1);
                    // Each branch borrows on its own: the first's loans are given back while
                    // the second is written, then taken again.
                    let mark = self.lends.len();
                    let a = self.mutref(d - 1);
                    let first: Vec<(usize, bool)> = self.lends.drain(mark..).collect();
                    self.release(first.clone());
                    let b = self.mutref(d - 1);
                    for (i, excl) in first {
                        self.lend(i, excl);
                    }
                    Some(format!("if {c} {{ {a} }} else {{ {b} }}"))
                }
            };
            if let Some(g) = got {
                return g;
            }
        }
        // A borrow of a fresh block's local: what `R-Escape` judges.
        let x = self.fresh("t");
        format!("{{ let {x} = {}; &mut {x} }}", self.rng.below(10))
    }

    fn boolean(&mut self, d: u32) -> String {
        match self.rng.weighted(&[1, 3, 3, 1]) {
            0 => ["true", "false"][self.rng.below(2)].into(),
            1 => "coin()".into(),
            2 => {
                let op = ["<", ">", "==", "<="][self.rng.below(4)];
                format!("{} {op} {}", self.int(d.min(1)), self.int(d.min(1)))
            }
            _ => match self.self_field(FieldTy::Bool) {
                Some((f, _)) => format!("self.{f}"),
                None => "coin()".into(),
            },
        }
    }

    fn variant(&mut self, d: u32) -> String {
        let i = self.rng.below(self.variants.len());
        let (name, payload) = self.variants[i].clone();
        match payload {
            None => name,
            Some(t) => format!("{name}({})", self.expr(t, d.min(1))),
        }
    }

    /// A `match` on an enum local, or on an enum field of an `R` local (`x.f`), by value or by
    /// borrow (`&`, or `&mut` of a local), or through a `Box[_] N` local (`*b`, `&*b`,
    /// `&mut *b`), of type `Int`. A field or box is matched by value only when the enum is
    /// `copy`, but now and then (W-Move). `by_ref`: `None` by value, else whether the borrow is
    /// `&mut`. `mu`: by `&mut` of an enum local, where one is not lent. In a deref-only program
    /// (`Gen::deref`), `&mut` more often, now and then of an ill-typed place (`bad_scrutinee`),
    /// and an `&mut` binder used only as `*b` and `*b = v` but now and then (`whole_use`).
    fn matching(&mut self, d: u32, mu: bool) -> Option<String> {
        let field = match self.rec_field(T::Enum) {
            Some(f) if !mu && self.rng.chance(0.4) => self.local(T::Rec).map(|i| (i, f)),
            _ => None,
        };
        let boxed = if field.is_none() && (self.boxes || self.owners) && self.rng.chance(0.4) {
            self.box_of(T::Enum, usize::MAX, false)
        } else {
            None
        };
        let (scrut, by_ref) = match (field, boxed) {
            (Some((i, f)), _) => {
                let by_ref = if self.enum_copy {
                    self.rng.chance(0.5)
                } else {
                    !self.rng.chance(0.05)
                };
                let amp = if by_ref { "&" } else { "" };
                (
                    format!("{amp}{}.{f}", self.locals[i].name),
                    by_ref.then_some(false),
                )
            }
            // The box is lent for the arms (R-Loan): `&mut *b` only of one not lent.
            (None, Some(b)) => {
                let x = self.locals[b].name.clone();
                let by_val = self.rng.chance(if self.enum_copy { 0.4 } else { 0.03 });
                if by_val {
                    (format!("*{x}"), None)
                } else if self.locals[b].shared == 0 && self.rng.chance(0.3) {
                    self.lend(b, true);
                    (format!("&mut *{x}"), Some(true))
                } else {
                    self.lend(b, false);
                    (format!("&*{x}"), Some(false))
                }
            }
            (None, None) => {
                let mode = if mu {
                    2
                } else {
                    self.rng.weighted(&[4, 3, if self.deref { 6 } else { 3 }])
                };
                // The scrutinee is lent for the arms (R-Loan): `&mut` only of one not lent.
                let excl = match mode {
                    2 => self.free_below(T::Enum, usize::MAX),
                    _ => None,
                };
                match (mode, excl) {
                    (2, _) if self.deref && self.rng.chance(0.06) => {
                        (self.bad_scrutinee(), Some(true))
                    }
                    (0, _) => {
                        let e = self.local(T::Enum)?;
                        (self.read(e), None)
                    }
                    (_, Some(e)) => {
                        self.lend(e, true);
                        (format!("&mut {}", self.locals[e].name), Some(true))
                    }
                    _ => {
                        let e = self.local(T::Enum)?;
                        self.lend(e, false);
                        (format!("&{}", self.locals[e].name), Some(false))
                    }
                }
            }
        };
        let variants = self.variants.clone();
        let mut arms = Vec::new();
        for (v, payload) in variants {
            self.push_scope();
            let arm = match payload {
                None => format!("{v} => {}", self.int(d.saturating_sub(1))),
                Some(t) => {
                    // By borrow, a payload binder is a borrow of the payload; a `&&Int` or
                    // `&mut &Int` is declared as `Str`, which no expression asks a local for.
                    let bt = match (by_ref, t) {
                        (Some(false), T::Int) => T::Ref,
                        (Some(true), T::Int) => T::MutRef,
                        (Some(_), _) => T::Str,
                        (None, t) => t,
                    };
                    let b = self.declare(bt);
                    let use_it = match (by_ref, t) {
                        (Some(_), T::Int) => format!("*{b}"),
                        // `**b` would name a deref-only program's `&mut` binder whole.
                        (Some(true), _) if self.deref => self.rng.below(10).to_string(),
                        (Some(_), _) => format!("**{b}"),
                        (None, T::Int) => b.clone(),
                        (None, _) => format!("*{b}"),
                    };
                    let body = if by_ref == Some(true) && self.deref && self.rng.chance(0.05) {
                        self.whole_use(&b, d.saturating_sub(1))
                    } else {
                        match self.rng.below(10) {
                            // A write through the `&mut` payload binder, then its read.
                            0..4 if bt == T::MutRef => {
                                let i = self.locals.len() - 1;
                                let w = self.write_through(i, d.saturating_sub(1));
                                format!("{{ {w}; {use_it} }}")
                            }
                            0..6 => use_it,
                            _ => self.int(d.saturating_sub(1)),
                        }
                    };
                    format!("{v}({b}) => {body}")
                }
            };
            let mut dropped = Vec::new();
            self.pop_scope(&mut dropped);
            arms.push(arm);
        }
        Some(format!("match {scrut} {{ {} }}", arms.join(", ")))
    }

    /// An ill-typed `match &mut` scrutinee of a deref-only program (decision 3522): `&mut y` of
    /// an `Int` local not lent, or of a name not in scope (W-Name).
    fn bad_scrutinee(&mut self) -> String {
        match self.free_below(T::Int, usize::MAX) {
            Some(i) if self.rng.chance(0.6) => {
                self.lend(i, true);
                format!("&mut {}", self.locals[i].name)
            }
            _ => format!("&mut {}", self.fresh("nx")),
        }
    }

    /// A use of `match &mut` binder `b` other than `*b` or `*b = v`, which counts as the
    /// program's `&mut` (decision 3522): `(*b).f` of a field no payload has, `b` under a
    /// shadowing `let b`, `let y = b;` then `*y` (ill-typed for an `&mut &Int`), or `b` passed
    /// for a callee's `Int` parameter (ill-typed), as `{ let y = f(…); n }`.
    fn whole_use(&mut self, b: &str, d: u32) -> String {
        let moved = |g: &mut Self| {
            let y = g.fresh("y");
            format!("{{ let {y} = {b}; *{y} }}")
        };
        match self.rng.below(4) {
            0 => {
                let n = self.rec.as_ref().map_or(0, |r| r.fields.len());
                let f = (self.pick_idx(n))
                    .and_then(|j| self.rec.as_ref().map(|r| r.fields[j].0.clone()));
                format!("(*{b}).{}", f.unwrap_or_else(|| "f0".into()))
            }
            1 => format!("{{ let {b} = {}; {b} }}", self.rng.below(10)),
            2 => self.call_with(b, d).unwrap_or_else(|| moved(self)),
            _ => moved(self),
        }
    }

    /// `{ let y = f(…); n }`, `b` passed for one of callee `f`'s `Int` parameters
    /// (`whole_use`), where some `f` has one and its capabilities are in scope.
    fn call_with(&mut self, b: &str, d: u32) -> Option<String> {
        let cands: Vec<usize> = (0..self.callable)
            .filter(|&f| self.funcs[f].tps.is_empty())
            .filter(|&f| self.funcs[f].params.iter().any(|p| p.1 == T::Int))
            .filter(|&f| self.handler.is_none_or(|h| self.funcs[f].reach <= h))
            .collect();
        let f = cands[self.pick_idx(cands.len())?];
        let mut caps = Vec::new();
        for j in 0..self.funcs[f].caps.len() {
            caps.push(self.cap_of(self.funcs[f].caps[j].1)?);
        }
        let params: Vec<T> = self.funcs[f].params.iter().map(|p| p.1).collect();
        let ints: Vec<usize> = (0..params.len()).filter(|&j| params[j] == T::Int).collect();
        let at = ints[self.rng.below(ints.len())];
        let args: Vec<String> = (params.iter().enumerate())
            .map(|(j, &t)| {
                if j == at {
                    b.to_string()
                } else {
                    self.expr(t, d)
                }
            })
            .collect();
        self.reach = self.reach.max(self.funcs[f].reach);
        let name = &self.funcs[f].name;
        let call = if caps.is_empty() {
            format!("{name}({})", args.join(", "))
        } else {
            format!("{name}[{}]({})", caps.join(", "), args.join(", "))
        };
        let y = self.fresh("y");
        Some(format!("{{ let {y} = {call}; {} }}", self.rng.below(10)))
    }

    /// `*r = v` through `&mut` local `i`, which `v` may read but not move or reborrow.
    fn write_through(&mut self, i: usize, d: u32) -> String {
        self.locals[i].shared += 1;
        let v = self.int(d);
        self.locals[i].shared -= 1;
        format!("*{} = {v}", self.locals[i].name)
    }

    fn unit(&mut self, d: u32) -> String {
        for _ in 0..4 {
            let got = match self.rng.weighted(&[1, 3, 3, 3, 3, 3, 1, 2, 3]) {
                0 => Some("()".into()),
                1 => Some(format!("event(\"{}\")", self.fresh("e"))),
                2 => self.local(T::Int).map(|i| {
                    let x = self.locals[i].name.clone();
                    format!("{x} = {}", self.int(d.saturating_sub(1)))
                }),
                3 => self.local(T::Ref).map(|i| {
                    let x = self.locals[i].name.clone();
                    let mark = self.lends.len();
                    let v = self.reference(d.saturating_sub(1));
                    // The stored borrow lends for as long as `x` lives.
                    self.hold_since(mark, i);
                    format!("{x} = {v}")
                }),
                4 => self.perform(T::Unit, d),
                5 => {
                    let f = [FieldTy::Int, FieldTy::Ref, FieldTy::Bool][self.rng.below(3)];
                    self.self_field(f).and_then(|(name, mutable)| {
                        // Mostly the `mut` ones: a write of another is R-SharedState.
                        (mutable || self.rng.chance(0.1)).then(|| {
                            let v = match f {
                                FieldTy::Int => self.int(d.saturating_sub(1)),
                                FieldTy::Ref => self.reference(d.saturating_sub(1)),
                                _ => self.boolean(d.saturating_sub(1)),
                            };
                            format!("self.{name} = {v}")
                        })
                    })
                }
                6 => self.call(T::Unit, d),
                7 => self.field_write(d.saturating_sub(1)),
                // A write through an `&mut` not lent.
                _ => (self.free_below(T::MutRef, usize::MAX))
                    .map(|i| self.write_through(i, d.saturating_sub(1))),
            };
            if let Some(g) = got {
                return g;
            }
        }
        "()".into()
    }

    // ---------------------------------------------------------------- statements and blocks

    /// A statement. The loans it takes end with it, but those of a `let` binding a value that
    /// may borrow, which last until the binder's scope ends.
    fn stmt(&mut self, out: &mut Vec<String>, d: u32) {
        self.held(out, |g, out| g.stmt_inner(out, d));
    }

    /// Statements `f` writes, as one statement for its loans (`stmt`).
    fn held(&mut self, out: &mut Vec<String>, f: impl FnOnce(&mut Self, &mut Vec<String>)) {
        let mark = self.lends.len();
        let n = self.locals.len();
        f(self, out);
        let holder = (self.locals.len() > n).then(|| self.locals.len() - 1);
        match holder {
            Some(i) if !matches!(self.locals[i].ty, T::Int | T::Bool | T::Unit) => {
                self.hold_since(mark, i);
            }
            _ => {
                let made: Vec<(usize, bool)> = self.lends.drain(mark..).collect();
                self.release(made);
            }
        }
    }

    fn stmt_inner(&mut self, out: &mut Vec<String>, d: u32) {
        let generic = (0..self.callable).any(|f| {
            !self.funcs[f].tps.is_empty() && self.handler.is_none_or(|h| self.funcs[f].reach <= h)
        });
        let w = [
            4,
            3,
            1,
            3,
            2,
            2,
            2,
            1,
            if self.deref { 0 } else { 3 },
            if generic { 4 } else { 0 },
            if self.tps.is_empty() { 0 } else { 5 },
            if self.boxes { 5 } else { 0 },
            if self.owners { 5 } else { 0 },
            1,
        ];
        match self.rng.weighted(&w) {
            0 => {
                let v = self.int(d);
                let x = self.declare(T::Int);
                out.push(format!("let {x} = {v};"));
            }
            1 => {
                let v = self.reference(d);
                let x = self.declare(T::Ref);
                out.push(format!("let {x} = {v};"));
            }
            2 if !self.variants.is_empty() => {
                let v = self.variant(d);
                let x = self.declare(T::Enum);
                out.push(format!("let {x} = {v};"));
            }
            3 => {
                let u = self.unit(d);
                out.push(format!("{u};"));
            }
            4 if self.strukt.is_some() => {
                let x = self.declare(T::Strukt);
                out.push(format!("let {x} = S {{}};"));
            }
            4 if self.rec.is_some() && self.rng.chance(0.5) => {
                let v = self.rec_lit(d);
                let x = self.declare(T::Rec);
                out.push(format!("let {x} = {v};"));
            }
            5 => {
                // A guarded perform or call: its abort runs the guard.
                let e = self.int(d);
                let g = self.unit(0);
                let x = self.declare(T::Int);
                out.push(format!("let {x} = {e} on_abort {{ {g} }};"));
            }
            6 if d > 0 && self.spend() => {
                let w = self.with(d - 1);
                let x = self.declare(T::Int);
                if let Some(w) = w {
                    out.push(format!("let {x} = {w};"));
                } else {
                    out.push(format!("let {x} = {};", self.rng.below(10)));
                }
            }
            7 if d > 0 && self.spend() => {
                let c = self.boolean(d - 1);
                let a = self.block(T::Unit, d - 1);
                let b = self.block(T::Unit, d - 1);
                out.push(format!("if {c} {a} else {b};"));
            }
            8 if self.can_mutref() => {
                let v = self.mutref(d);
                let x = self.declare(T::MutRef);
                out.push(format!("let {x} = {v};"));
            }
            9 => self.gcall_stmt(out, d),
            10 => self.param_stmt(out),
            11 => self.box_stmt(out, d),
            12 => self.region_stmt(out, d),
            13 => self.ended_read_stmt(out),
            _ => {
                let t = if self.rng.chance(0.5) {
                    T::Rec
                } else {
                    T::Strukt
                };
                let s = self.local(t).map(|i| self.consume_struct(i));
                out.push(s.unwrap_or_else(|| format!("event(\"{}\");", self.fresh("e"))));
            }
        }
    }

    /// A write ending the shared loan of `x` a reference `r` holds, and a read through `r` on the
    /// same line (R-Loan clause 22, decision 7385): in an `if` arm, `x = v; let y = *r`,
    /// or in an `on_abort` guard no abort point runs after the write. A later use of `r`, or of
    /// another holder of a loan of `x`, is the same mistake or another.
    fn ended_read_stmt(&mut self, out: &mut Vec<String>) {
        let pairs: Vec<(usize, usize)> = (0..self.locals.len())
            .filter(|&r| self.locals[r].ty == T::Ref)
            .flat_map(|r| {
                (self.locals[r].holds.iter())
                    .filter(|&&(x, excl)| {
                        !excl && self.locals.get(x).is_some_and(|l| l.ty == T::Int)
                    })
                    .map(move |&(x, _)| (r, x))
            })
            .collect();
        let Some(j) = self.pick_idx(pairs.len()) else {
            out.push(format!("event(\"{}\");", self.fresh("e")));
            return;
        };
        let (r, x) = pairs[j];
        let (r, x) = (self.locals[r].name.clone(), self.locals[x].name.clone());
        let v = self.rng.below(10);
        let y = self.fresh("y");
        if self.rng.chance(0.5) {
            out.push(format!(
                "if coin() {{ {x} = {v}; let {y} = *{r}; () }} else {{ () }};"
            ));
        } else {
            let z = self.declare(T::Int);
            out.push(format!(
                "{x} = {v}; let {z} = {v} on_abort {{ let {y} = *{r}; () }};"
            ));
        }
    }

    /// A box statement (S6 R4): `let b = v;` of a box value (`box_value`), its type written now
    /// and then (`Box[heap]` in `main`); `let y = *b;` copying a `copy` struct or enum out
    /// (rarely another, W-Move); `let c = b;` moving one; or consuming one (`consume_box`),
    /// rarely used again then (W-Move, R-Escape). A box moved or consumed is mostly one of the
    /// innermost scope, as one consumed in a branch is consumed on that path only.
    fn box_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        let got = match self.rng.weighted(&[6, 2, 1, 3]) {
            0 => match self.box_inner() {
                // One whose glue's capability is not in scope is mostly not made here.
                Some(t)
                    if (self.box_source(t) || self.rng.chance(0.01))
                        && (self.glue_ready(t) || self.rng.chance(0.1)) =>
                {
                    let v = self.box_value(t, d);
                    let bt = Self::boxed(t);
                    let x = self.declare(bt);
                    let ann = if !self.rng.chance(0.35) {
                        String::new()
                    } else if self.main && self.rng.chance(0.5) {
                        format!(": Box[heap] {}", self.ty(t))
                    } else {
                        format!(": {}", self.ty(bt))
                    };
                    Some(format!("let {x}{ann} = {v};"))
                }
                _ => None,
            },
            1 => {
                let t = [T::Rec, T::Enum][self.rng.below(2)];
                match self.box_of(t, usize::MAX, false) {
                    Some(i) if self.copyable(t) || self.rng.chance(0.05) => {
                        let b = self.locals[i].name.clone();
                        let y = self.declare(t);
                        Some(format!("let {y} = *{b};"))
                    }
                    _ => None,
                }
            }
            2 => self.scoped_box().map(|i| {
                let ty = self.locals[i].ty;
                let b = self.read(i);
                let c = self.declare(ty);
                format!("let {c} = {b};")
            }),
            _ => self.scoped_box().map(|i| {
                let mut s = self.consume_box(i);
                if self.rng.chance(0.03) {
                    let b = self.locals[i].name.clone();
                    let z = self.fresh("z");
                    let read = match (self.locals[i].ty, self.rec_field(T::Int)) {
                        (T::Boxed(T::Rec) | T::RBox(T::Rec, _), Some(f)) => format!("{b}.{f}"),
                        _ => format!("&{b}"),
                    };
                    s = format!("{s} let {z} = {read};");
                }
                s
            }),
        };
        out.push(got.unwrap_or_else(|| format!("event(\"{}\");", self.fresh("e"))));
    }

    /// A box local to move or consume (`box_local`), mostly of the innermost scope.
    fn scoped_box(&mut self) -> Option<usize> {
        let start = self.scopes.last().copied().unwrap_or(0);
        let all = self.rng.chance(0.03);
        let ids: Vec<usize> = (0..self.locals.len())
            .filter(|&i| {
                (all || i >= start) && matches!(self.locals[i].ty, T::Boxed(_) | T::RBox(..))
            })
            .filter(|&i| {
                let l = &self.locals[i];
                !l.gone && l.excl == 0 && l.shared == 0 && self.keep != Some(i)
            })
            .collect();
        let j = self.pick_idx(ids.len())?;
        Some(ids[j])
    }

    /// Declares the user allocator handlers (S6 R7), in a program with boxes and no owner: one
    /// `Alloc` over `up: Alloc` serving `up`'s region (`region up`), now and then a second, or a
    /// `Free` over `up: Free`. A clause `event`s now and then, and gives its request or block to
    /// `up`; now and then an `alloc` aborts on `coin()`'s path (R-Edge clause 11) and a `free`
    /// takes nothing back (`discard m`); rarely a `free` drops its block (R-Linear) or `region`
    /// names no capability (W-Name).
    fn declare_allocs(&mut self) {
        if !self.boxes || self.owners || !self.rng.chance(0.35) {
            return;
        }
        for k in 0..1 + self.rng.below(2) {
            let alloc = k == 0 || self.rng.chance(0.5);
            let ev = |g: &mut Self, what: &str| {
                if g.rng.chance(0.5) {
                    format!("event(\"{what}{k}\"); ")
                } else {
                    String::new()
                }
            };
            let region = if self.rng.chance(0.02) { "zz" } else { "up" };
            let free = match self.rng.weighted(&[12, 2, 1]) {
                0 => format!("{}up.free(m)", ev(self, "f")),
                1 => format!("{}discard m", ev(self, "f")),
                _ => "()".into(),
            };
            let free = format!("tail free(m: Mem[_]) {{ {free} }}");
            let (name, item) = if alloc {
                let get = match self.rng.weighted(&[5, 1]) {
                    0 => format!("{}up.alloc(l)", ev(self, "a")),
                    _ => "if coin() { abort(0) } else { up.alloc(l) }".into(),
                };
                let name = format!("UA{k}");
                let item = format!(
                    "handler {name}[up: Alloc] for Alloc region {region} {{ fallible alloc(l: \
                     Layout) {{ {get} }} {free} tail resize(m: &mut Mem[_], l: Layout) {{ \
                     up.resize(m, l) }} }}"
                );
                (name, item)
            } else {
                let name = format!("UF{k}");
                let item =
                    format!("handler {name}[up: Free] for Free region {region} {{ {free} }}");
                (name, item)
            };
            self.extra.push(item);
            self.allocs.push((name, if alloc { ALLOC } else { FREE }));
        }
    }

    /// `let z = with a = UA[c] { … n };` of a user allocator over a capability of its effect in
    /// scope (S6 R7), mostly first `let b = new[a] …;` through an `Alloc` one, then box
    /// statements (`box_stmt`) that allocate through it and reclaim through it (`destroy`,
    /// `destroy[a]`, the scope's end), now and then another such `with` inside.
    fn alloc_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        let Some(j) = self.pick_idx(self.allocs.len()) else {
            return;
        };
        let (name, e) = self.allocs[j].clone();
        let Some(up) = self.cap_of(e) else {
            out.push(format!("event(\"{}\");", self.fresh("e")));
            return;
        };
        let w = self.fresh("ua");
        self.caps.push((w.clone(), e));
        self.push_scope();
        let mut inner = Vec::new();
        if e == ALLOC
            && self.rng.chance(0.8)
            && let Some(t) = self.box_inner()
            && self.glue_ready(t)
        {
            let lit = self.box_lit(t, d);
            let b = self.declare(Self::boxed(t));
            inner.push(format!("let {b} = new[{w}] {lit};"));
        }
        for _ in 0..1 + self.rng.below(3) {
            if d > 0 && self.rng.chance(0.2) {
                self.alloc_stmt(&mut inner, d - 1);
            } else {
                self.box_stmt(&mut inner, d);
            }
        }
        self.pop_scope(&mut inner);
        self.caps.pop();
        let z = self.fresh("z");
        let n = self.rng.below(10);
        out.push(format!(
            "let {z} = with {w} = {name}[{up}] {{ {} {n} }};",
            inner.join(" ")
        ));
    }

    /// A region statement (S6 R5) over the live owners and what their regions hold: a new owner
    /// `let o = arena[c]();`, an activation (`activation`), `new[o.alloc] …` (`region_new`),
    /// `alloc_ref`/`leak_ref` (`region_ref`), `let y = *r;` of a `copy` value (rarely another,
    /// W-Move), a release (`release`), an owner in a block (`owner_block`), or a box in a region
    /// consumed or moved.
    fn region_stmt(&mut self, out: &mut Vec<String>, d: u32) {
        let has = !self.live_owners().is_empty();
        let alloc = self.caps.iter().any(|c| c.1 == ALLOC);
        let rboxes = (self.locals.iter()).any(|l| matches!(l.ty, T::RBox(..)) && !l.gone);
        let w = [
            match (alloc, has) {
                (false, _) => 0,
                (true, false) => 8,
                (true, true) => 2,
            },
            if has { 4 } else { 0 },
            match (self.active.is_empty(), has) {
                (false, _) => 4,
                (true, true) => 1,
                (true, false) => 0,
            },
            if has { 4 } else { 0 },
            if has { 2 } else { 0 },
            if has { 2 } else { 0 },
            if alloc { 1 } else { 0 },
            if rboxes { 2 } else { 0 },
            if alloc { 3 } else { 0 },
            3,
        ];
        let got = match self.rng.weighted(&w) {
            0 => self.new_owner(),
            1 => self.activation(d),
            2 => self.region_new(d),
            3 => (self.pick_owner(false)).map(|(i, r)| self.region_ref(i, r, d)),
            4 if self.rng.chance(0.5) => self.ref_copy(),
            4 => self.ref_write(d),
            5 => self.release_region(out),
            6 => self.owner_block(d),
            8 => self.released_owner(d),
            7 => self.scoped_box().map(|i| {
                if self.rng.chance(0.7) {
                    self.consume_box(i)
                } else {
                    let ty = self.locals[i].ty;
                    let b = self.read(i);
                    let c = self.declare(ty);
                    format!("let {c} = {b};")
                }
            }),
            _ => self.owner_pos(),
        };
        out.push(got.unwrap_or_else(|| format!("event(\"{}\");", self.fresh("e"))));
    }

    /// `let o = arena[c]();` of an `Alloc` capability `c` in scope, now and then `let o: Arena`.
    fn new_owner(&mut self) -> Option<String> {
        let c = self.cap_of(ALLOC)?;
        let (o, _) = self.declare_owner();
        let ann = if self.rng.chance(0.2) { ": Arena" } else { "" };
        Some(format!("let {o}{ann} = arena[{c}]();"))
    }

    /// An owner in a position other than a `let` (S6 R6c), over the items `owner_items` writes:
    /// an owner borrowed into a call (`ownpeek(&o)`, `alloc_ref(*m, v)` there), moved into one
    /// (`owneat(o)`, which releases its region), returned by one (`ownmake[c]()`), held in a
    /// field and overwritten (`h.o = arena[c]()`, the old owner released), an arena over a
    /// region capability (`arena[o.alloc]()` inside `with o`), `alloc_ref(*m, v)` of a local
    /// borrow, an op's owner parameter (`b.ownuse(arena[c]())`), and rarely a result naming an
    /// owner parameter's region (`ownref`, R-Escape).
    fn owner_pos(&mut self) -> Option<String> {
        let c = self.cap_of(ALLOC);
        let form = self.rng.weighted(&[3, 2, 2, 2, 2, 2, 2, 1]);
        let y = self.fresh("y");
        match form {
            0 | 1 | 4 | 5 => {
                let (i, _) = self.pick_owner(form == 1)?;
                let o = self.locals[i].name.clone();
                let n = self.rng.below(10);
                Some(match form {
                    0 => format!("let {y} = ownpeek(&{o});"),
                    1 => {
                        self.locals[i].gone = true;
                        format!("let {y} = owneat({o});")
                    }
                    4 => format!(
                        "let {y} = with {o} {{ let q = arena[{o}.alloc](); let z = alloc_ref(q, {n}); *z }};"
                    ),
                    _ => format!("let {y} = {{ let m = &{o}; let z = alloc_ref(*m, {n}); *z }};"),
                })
            }
            2 => {
                let c = c?;
                let (o, _) = self.declare_owner();
                Some(format!("let {o} = ownmake[{c}]();"))
            }
            3 => {
                let c = c?;
                let n = self.rng.below(10);
                Some(format!(
                    "let {y} = {{ let h = OwnHold {{ o: arena[{c}](), n: {n} }}; h.o = arena[{c}](); h.n }};"
                ))
            }
            6 => {
                let c = c?;
                Some(format!(
                    "let {y} = with b = OwnH {{ b.ownuse(arena[{c}]()) }};"
                ))
            }
            _ => {
                let c = c?;
                if !self.ownref {
                    return None;
                }
                Some(format!("let {y} = {{ let z = ownref(arena[{c}]()); *z }};"))
            }
        }
    }

    /// The items `owner_pos` uses (S6 R6c): a struct holding an owner, functions taking an owner
    /// or a borrow of one and returning one, and an effect whose op takes an owner.
    fn owner_items(&mut self, items: &mut Vec<String>) {
        let n = self.rng.below(10);
        items.push("struct OwnHold: forget { o: Arena, n: Int }".into());
        items.push(format!(
            "fn ownpeek(m: &Arena) -> Int {{ let r = alloc_ref(*m, {n}); *r }}"
        ));
        let eat = if self.rng.chance(0.3) {
            "{ let p = a; let r = alloc_ref(p, 2); *r }"
        } else {
            "{ let r = alloc_ref(a, 2); *r }"
        };
        items.push(format!("fn owneat(a: Arena) -> Int {eat}"));
        items.push("fn ownmake[c: Alloc]() -> Arena { arena[c]() }".into());
        self.ownref = self.rng.chance(0.1);
        if self.ownref {
            items.push("fn ownref(a: Arena) -> Ref[a] Int { alloc_ref(a, 7) }".into());
        }
        let kind = if self.rng.chance(0.2) {
            "raise"
        } else {
            "tail"
        };
        let (ret, body) = if kind == "raise" {
            ("!", "{ let r = alloc_ref(a, 3); *r }")
        } else {
            ("Int", "{ let r = alloc_ref(a, 3); *r }")
        };
        items.push(format!(
            "effect OwnE {{ {kind} op ownuse(a: Arena) -> {ret}; }}"
        ));
        items.push(format!(
            "handler OwnH for OwnE {{ {kind} ownuse(a: Arena) {body} }}"
        ));
    }

    /// A new owner local, of a new region.
    fn declare_owner(&mut self) -> (String, u16) {
        let r = self.regions.len() as u16;
        let o = self.declare(T::Owner(r));
        self.regions.push(o.clone());
        (o, r)
    }

    /// A live owner local and its region; `inner`: mostly one of the innermost scope and not
    /// being activated, which a release or move may take (as `scoped_box`).
    fn pick_owner(&mut self, inner: bool) -> Option<(usize, u16)> {
        let start = self.scopes.last().copied().unwrap_or(0);
        let all = !inner || self.rng.chance(0.03);
        let ids: Vec<usize> = (self.live_owners().into_iter())
            .filter(|&i| {
                all || (i >= start
                    && !matches!(self.locals[i].ty, T::Owner(r) if self.active.contains(&r)))
            })
            .collect();
        let j = self.pick_idx(ids.len())?;
        match self.locals[ids[j]].ty {
            T::Owner(r) => Some((ids[j], r)),
            _ => None,
        }
    }

    /// `let x = with o { … };` of an owner `o`: an `Int`, or a box in `o`'s region (a block
    /// ending in one, or `new[o.alloc] …` alone), its type written now and then (`Box[o] t`;
    /// rarely `Box[_] t`, W-Type).
    fn activation(&mut self, d: u32) -> Option<String> {
        let (i, r) = self.pick_owner(false)?;
        let o = self.locals[i].name.clone();
        let inner = match self.box_inner() {
            Some(t) if self.rng.chance(0.5) && (self.glue_ready(t) || self.rng.chance(0.1)) => {
                Some(t)
            }
            _ => None,
        };
        let deep = d > 0 && self.spend();
        self.active.push(r);
        let t = inner.map_or(T::Int, |t| T::RBox(Self::stat(t), r));
        // Now and then the body is a call the region instantiates (`f[o.alloc](…)`).
        self.want_region = true;
        let called = if self.rng.chance(0.6) {
            self.call(t, d.max(1))
        } else {
            None
        };
        self.want_region = false;
        let body = match (called, inner) {
            (Some(c), _) => format!("{{ {c} }}"),
            (None, Some(_)) if deep => self.block(t, d - 1),
            (None, Some(it)) => {
                let c = self.region_cap(r, true);
                format!("{{ new[{c}] {} }}", self.box_lit(it, 0))
            }
            (None, None) if deep => self.block(T::Int, d - 1),
            (None, None) => format!("{{ {} }}", self.int(0)),
        };
        self.active.pop();
        let x = self.declare(t);
        let ann = match inner {
            Some(it) if self.rng.chance(0.3) => {
                let shown = if self.rng.chance(0.05) {
                    Self::boxed(it)
                } else {
                    t
                };
                format!(": {}", self.ty(shown))
            }
            _ => String::new(),
        };
        Some(format!("let {x}{ann} = with {o} {body};"))
    }

    /// `let b = new[o.alloc] …;` inside the innermost activation `with o`; now and then outside
    /// it, of any owner (R-Owner).
    fn region_new(&mut self, d: u32) -> Option<String> {
        let r = match self.active.last() {
            Some(&r) if self.owner(r).is_some() => r,
            _ if self.rng.chance(0.1) => self.pick_owner(false)?.1,
            _ => return None,
        };
        let t = self.box_inner()?;
        let bt = T::RBox(Self::stat(t), r);
        let c = self.region_cap(r, true);
        let v = self.box_lit(t, d);
        let x = self.declare(bt);
        let ann = if self.rng.chance(0.3) {
            format!(": {}", self.ty(bt))
        } else {
            String::new()
        };
        Some(format!("let {x}{ann} = new[{c}] {v};"))
    }

    /// `let r = alloc_ref(o, v);` or `leak_ref(o, v)` of owner local `i` (region `r`), `v` of
    /// `ref_inner`, its type written now and then (`Ref[o] t`; rarely `Ref[_] t`, W-Type);
    /// inside `with o`, now and then of a box `new[o.alloc] …`: `leak_ref` gives it up, which
    /// `alloc_ref` may not (R-RegionRef).
    fn region_ref(&mut self, i: usize, r: u16, d: u32) -> String {
        let o = self.locals[i].name.clone();
        let f = ["alloc_ref", "leak_ref"][self.rng.weighted(&[3, 1])];
        if self.active.last() == Some(&r)
            && self.rng.chance(0.15)
            && let Some(t) = self.box_inner()
        {
            let c = self.region_cap(r, true);
            let v = self.box_lit(t, d);
            // A `Ref` to a box, which no production reads.
            let x = self.declare(T::Str);
            return format!("let {x} = {f}({o}, new[{c}] {v});");
        }
        let t = self.ref_inner();
        let v = self.expr(t, d.saturating_sub(1));
        let rt = T::RRef(Self::stat(t), r);
        let x = self.declare(rt);
        let ann = if !self.rng.chance(0.25) {
            String::new()
        } else if self.rng.chance(0.05) {
            format!(": Ref[_] {}", self.ty(t))
        } else {
            format!(": {}", self.ty(rt))
        };
        format!("let {x}{ann} = {f}({o}, {v});")
    }

    /// A write through a `Ref`: `r.f = v` of a `Ref[o] R` (rarely of a borrow field: R-Store),
    /// rarely `*r = v` of a `Ref[o] Int` (W-Type: a `Ref` is written only through a field).
    fn ref_write(&mut self, d: u32) -> Option<String> {
        let t = if self.rng.chance(0.05) {
            T::Int
        } else {
            T::Rec
        };
        let i = self.ref_of(t)?;
        let r = self.locals[i].name.clone();
        if t == T::Int {
            return Some(format!("*{r} = {};", self.int(d)));
        }
        let ft = [T::Int, T::Bool, T::Ref][self.rng.weighted(&[6, 2, 1])];
        let f = self.rec_field(ft)?;
        let v = match ft {
            T::Int => self.int(d),
            T::Bool => self.boolean(d),
            _ => self.reference(d),
        };
        Some(format!("{r}.{f} = {v};"))
    }

    /// `let y = *r;` copying a `copy` value out of a `Ref` (rarely another: W-Move).
    fn ref_copy(&mut self) -> Option<String> {
        let t = [T::Int, T::Rec, T::Enum][self.rng.weighted(&[2, 3, 1])];
        let i = self.ref_of(t)?;
        if !self.copyable(t) && !self.rng.chance(0.05) {
            return None;
        }
        let r = self.locals[i].name.clone();
        let y = self.declare(t);
        Some(format!("let {y} = *{r};"))
    }

    /// A release of a region, mostly of an owner of the innermost scope not being activated
    /// (else R-Owner, region-liveness): `destroy o;`, `o = arena[c]();` (`o` then owns a new
    /// region), or a move `let p = o;` (the region renamed). `destroy` and the overwrite consume
    /// the region's boxes first (now and then not: R-Escape), and now and then a `Ref` into it
    /// is read after (R-Escape).
    fn release_region(&mut self, out: &mut Vec<String>) -> Option<String> {
        let (i, r) = self.pick_owner(true)?;
        let o = self.locals[i].name.clone();
        let alloc = self.caps.iter().any(|c| c.1 == ALLOC);
        // weir types the new arena apart from the owner's region (W-Type): rarely.
        let form = self.rng.weighted(&[4, if alloc { 1 } else { 0 }, 4]);
        if form == 2 {
            self.locals[i].gone = true;
            let p = self.declare(T::Owner(r));
            self.regions[usize::from(r)] = p.clone();
            let ann = if self.rng.chance(0.2) { ": Arena" } else { "" };
            return Some(format!("let {p}{ann} = {o};"));
        }
        let boxes: Vec<usize> = (0..self.locals.len())
            .filter(|&j| matches!(self.locals[j].ty, T::RBox(_, q) if q == r))
            .filter(|&j| {
                let l = &self.locals[j];
                !l.gone && l.excl == 0 && l.shared == 0 && self.keep != Some(j)
            })
            .collect();
        for j in boxes {
            if self.rng.chance(0.92) {
                let s = self.consume_box(j);
                out.push(s);
            }
        }
        let stale = (0..self.locals.len())
            .find(|&j| self.locals[j].ty == T::RRef(&T::Int, r) && !self.locals[j].gone)
            .filter(|_| self.rng.chance(0.05))
            .map(|j| self.locals[j].name.clone());
        let s = if form == 0 {
            self.locals[i].gone = true;
            format!("destroy {o};")
        } else {
            let c = self.cap_of(ALLOC)?;
            let q = self.regions.len() as u16;
            self.regions.push(o.clone());
            self.locals[i].ty = T::Owner(q);
            format!("{o} = arena[{c}]();")
        };
        Some(match stale {
            Some(x) => {
                let z = self.declare(T::Int);
                format!("{s} let {z} = *{x};")
            }
            None => s,
        })
    }

    /// An owner in a block: `let v = { let o = arena[c](); …; e };` where `e` is mostly an
    /// `Int` (read through what the region holds), now and then a `Ref` into it or a box in it,
    /// which outlives its owner (R-Escape, W-Type).
    fn owner_block(&mut self, d: u32) -> Option<String> {
        let c = self.cap_of(ALLOC)?;
        self.push_scope();
        let (o, r) = self.declare_owner();
        let mut inner = vec![format!("let {o} = arena[{c}]();")];
        let escape = self.rng.weighted(&[16, 1, 1]);
        if escape == 0 {
            let i = self.locals.len() - 1;
            let s = self.region_ref(i, r, d);
            inner.push(s);
            if d > 0 {
                for _ in 0..self.rng.below(2) {
                    self.stmt(&mut inner, d - 1);
                }
            }
        }
        let (tail, t) = match (escape, self.box_inner()) {
            (1, _) => {
                let it = self.ref_inner();
                let v = self.expr(it, 0);
                (format!("alloc_ref({o}, {v})"), T::RRef(Self::stat(it), r))
            }
            (2, Some(it)) => {
                let c = self.region_cap(r, true);
                let v = self.box_lit(it, 0);
                (
                    format!("with {o} {{ new[{c}] {v} }}"),
                    T::RBox(Self::stat(it), r),
                )
            }
            _ => (self.int(d.min(1)), T::Int),
        };
        let mut ends = Vec::new();
        self.pop_scope(&mut ends);
        if ends.is_empty() {
            inner.push(tail);
        } else {
            let v = self.fresh("v");
            inner.push(format!("let {v} = {tail};"));
            inner.extend(ends);
            inner.push(v);
        }
        let y = self.declare(t);
        Some(format!("let {y} = {{ {} }};", inner.join(" ")))
    }

    /// A tracked arena or pool (S6 R6a) in a block of its own over an `Alloc` in scope:
    /// `let v = { let o = tracked_arena[c](); let x = alloc_ref(o, e); …; destroy[…] o; 0 };`,
    /// whose release runs the stored values' glue, or `{ let o = pool[c](); let g = gen_new(o,
    /// e); …; destroy o; 0 }` with `gen_live`, `gen_get`, `gen_set`, `gen_free`, `*[pa] g` reads
    /// and writes through a `Panic` in scope (none written without one: R-GenCheck), now and
    /// then after `gen_free` (the generation check's `pa.panic`); rarely the owner is left
    /// undestroyed (W-ExplicitDrop).
    fn released_owner(&mut self, d: u32) -> Option<String> {
        let c = self.cap_of(ALLOC)?;
        let d = d.saturating_sub(1);
        let o = self.fresh("o");
        let mut inner = Vec::new();
        let t = if self.rng.chance(0.5) {
            inner.push(format!("let {o} = tracked_arena[{c}]();"));
            let mut cands = vec![T::Int];
            if self.rec.is_some() {
                cands.push(T::Rec);
            }
            if !self.variants.is_empty() {
                cands.push(T::Enum);
            }
            if self.strukt.is_some() {
                cands.push(T::Strukt);
            }
            let t = cands[self.rng.below(cands.len())];
            for _ in 0..=self.rng.below(2) {
                let v = self.expr(t, d);
                let x = self.fresh("x");
                inner.push(format!("let {x} = alloc_ref({o}, {v});"));
            }
            t
        } else {
            inner.push(format!("let {o} = pool[{c}]();"));
            let caps = match self.cap_of(1) {
                Some(pa) if !self.rng.chance(0.05) => format!("[{pa}]"),
                _ => String::new(),
            };
            let g = self.fresh("g");
            let v = self.expr(T::Int, d);
            inner.push(format!("let {g} = gen_new({o}, {v});"));
            let mut freed = false;
            for _ in 0..=self.rng.below(3) {
                let y = self.fresh("y");
                let s = match self.rng.below(6) {
                    1 => format!("let {y} = gen_get{caps}({g});"),
                    2 => format!("let {y} = gen_set{caps}({g}, {});", self.expr(T::Int, d)),
                    3 => format!("let {y} = *{caps} {g};"),
                    4 => format!("*{caps} {g} = {};", self.expr(T::Int, d)),
                    5 if !freed && self.rng.chance(0.3) => {
                        freed = true;
                        format!("let {y} = gen_free{caps}({o}, {g});")
                    }
                    _ => format!("let {y} = gen_live({o}, {g});"),
                };
                inner.push(s);
            }
            T::Int
        };
        if !self.rng.chance(0.04) {
            inner.push(match self.kind_of(t) {
                Some((_, Some(Some(e)))) if t != T::Int => match self.cap_of(e) {
                    Some(g) => format!("destroy[{g}] {o};"),
                    None => format!("destroy {o};"),
                },
                _ => format!("destroy {o};"),
            });
        }
        inner.push(self.int(0));
        let y = self.declare(T::Int);
        Some(format!("let {y} = {{ {} }};", inner.join(" ")))
    }

    /// A statement of a generic body over its type parameter values: consuming one (`consume`;
    /// mostly one of the innermost scope, as one consumed in a branch is consumed on that path
    /// only), rebinding one (`let y: U = x;`), copying one out of an `&U` (`let y: U = *r;`,
    /// mostly where `U: copy`), or a write `*r = x` through an `&mut U`, which drops the value
    /// it overwrites.
    fn param_stmt(&mut self, out: &mut Vec<String>) {
        let start = self.scopes.last().copied().unwrap_or(0);
        // Locals by index and type parameter: values owed and not lent, and `&U` ones.
        let (mut vals, mut refs) = (Vec::new(), Vec::new());
        for (i, l) in self.locals.iter().enumerate() {
            match l.ty {
                T::Param(k) if self.owed(i) && l.excl == 0 && l.shared == 0 => vals.push((i, k)),
                T::ParamRef(k) if !l.gone => refs.push((i, k)),
                _ => {}
            }
        }
        let got = match self.rng.weighted(&[5, 2, 1, 1]) {
            0 => {
                let mine: Vec<usize> = (vals.iter())
                    .filter(|v| v.0 >= start)
                    .map(|v| v.0)
                    .collect();
                let from = if mine.is_empty() || self.rng.chance(0.03) {
                    vals.iter().map(|v| v.0).collect()
                } else {
                    mine
                };
                (self.pick_idx(from.len())).map(|j| self.consume(from[j]))
            }
            1 => self.pick_idx(vals.len()).map(|j| {
                let (i, k) = vals[j];
                let x = self.read(i);
                let y = self.declare(T::Param(k));
                format!("let {y}: U{k} = {x};")
            }),
            2 => self.pick_idx(refs.len()).and_then(|j| {
                let (i, k) = refs[j];
                (self.tps[usize::from(k)].copy || self.rng.chance(0.1)).then(|| {
                    let r = self.locals[i].name.clone();
                    let y = self.declare(T::Param(k));
                    format!("let {y}: U{k} = *{r};")
                })
            }),
            _ => self.pick_idx(vals.len()).and_then(|j| {
                let (i, k) = vals[j];
                let r = self.free_below(T::ParamMut(k), usize::MAX)?;
                let r = self.locals[r].name.clone();
                let x = self.read(i);
                Some(format!("*{r} = {x};"))
            }),
        };
        out.push(got.unwrap_or_else(|| format!("event(\"{}\");", self.fresh("e"))));
    }

    fn block(&mut self, t: T, d: u32) -> String {
        let exit = self.exit_floor.take();
        self.push_scope();
        let mut out = Vec::new();
        for _ in 0..self.rng.below(3) {
            self.stmt(&mut out, d);
        }
        // A borrow the block hands out may not borrow its own locals, nor, as a unit's body,
        // the unit's.
        let floors = self.floors;
        if matches!(t, T::Ref | T::MutRef) {
            let start = self.scopes.last().copied().unwrap_or(0);
            let (b, r) = exit.unwrap_or((start, start));
            self.floors = (floors.0.min(start).min(b), floors.1.min(start).min(r));
        }
        let tail = self.expr(t, d);
        self.floors = floors;
        let x = self.fresh("v");
        // The tail is bound first, so the structs dropped at the scope's end come after it.
        let mut ends = Vec::new();
        self.pop_scope(&mut ends);
        if ends.is_empty() {
            out.push(tail);
        } else {
            out.push(format!("let {x} = {tail};"));
            out.extend(ends);
            out.push(x);
        }
        format!("{{ {} }}", out.join(" "))
    }

    /// `with c = H[Δ](fields) { body }` of type `Int`, for a handler whose Δ_inst is in scope. In
    /// a handler's code a handler not below it is installed inert: no `finally`, and its body
    /// does not name it, so no run recurses without end (`call`).
    fn with(&mut self, d: u32) -> Option<String> {
        let h = self.rng.below(self.handlers.len());
        let inert = self.handler.is_some_and(|me| h >= me);
        if inert && self.handlers[h].finally {
            return None;
        }
        let (c, head) = self.with_head(h)?;
        if !inert {
            self.caps.push((c.clone(), self.handlers[h].effect));
        }
        let body = self.block(T::Int, d);
        if !inert {
            self.caps.pop();
        }
        Some(format!("with {c} = {head} {body}"))
    }

    /// Whether handler `h`'s fields or its effect's ops name a box, which a region capability
    /// given to it would fix (outside the fragment: R-Home clause 14).
    fn names_region(&self, h: usize) -> bool {
        let hd = &self.handlers[h];
        let ops = &self.effects[hd.effect].ops;
        hd.fields.iter().any(|f| matches!(f.ty, FieldTy::Box(_)))
            || (ops.iter()).any(|o| o.params.iter().any(|p| matches!(p, T::Boxed(_))))
    }

    /// The region a `with` of handler `h` takes its `Alloc`s and `Free`s from, now and then:
    /// the innermost activation's for an `Alloc` (rarely another owner's: R-Owner), any live
    /// owner's for `Free`s only.
    fn handler_region(&mut self, h: usize) -> Option<u16> {
        let effs: Vec<usize> = self.handlers[h].caps.iter().map(|c| c.1).collect();
        if !effs.iter().any(|&e| matches!(e, ALLOC | FREE)) || !self.rng.chance(0.4) {
            return None;
        }
        if !effs.contains(&ALLOC) || self.rng.chance(0.05) {
            return self.pick_owner(false).map(|o| o.1);
        }
        self.active
            .last()
            .copied()
            .filter(|&r| self.owner(r).is_some())
    }

    /// The binder and `H[Δ](fields)` of a `with` of handler `h`, whose Δ_inst is in scope; now
    /// and then, for a handler whose fields and ops name no box, at an owner's region
    /// (`handler_region`): its `Alloc`s given `o.alloc`, its `Free`s `o.free`.
    fn with_head(&mut self, h: usize) -> Option<(String, String)> {
        let rg = if self.owners && !self.names_region(h) {
            self.handler_region(h)
        } else {
            None
        };
        let mut caps = Vec::new();
        for j in 0..self.handlers[h].caps.len() {
            caps.push(match (rg, self.handlers[h].caps[j].1) {
                (Some(r), ALLOC) => self.region_cap(r, true),
                (Some(r), FREE) => self.region_cap(r, false),
                (_, e) => self.cap_of(e)?,
            });
        }
        let fields: Vec<FieldTy> = self.handlers[h].fields.iter().map(|f| f.ty).collect();
        // A box field takes a box to move or make, now and then none (`box_value`).
        let unmade = (fields.iter())
            .any(|f| matches!(f, FieldTy::Box(T::Boxed(t)) if !self.box_source(**t)));
        if unmade && !self.rng.chance(0.03) {
            return None;
        }
        self.reach = self.reach.max(h + 1);
        let args: Vec<String> = (fields.iter())
            .map(|f| match f {
                FieldTy::Int => self.int(0),
                FieldTy::Bool => self.boolean(0),
                FieldTy::Ref => self.reference(0),
                FieldTy::Box(t) => self.expr(*t, 0),
                FieldTy::Queue(..) => "queue()".into(),
            })
            .collect();
        let c = self.fresh("w");
        let name = self.handlers[h].name.clone();
        let mut head = name;
        if !caps.is_empty() {
            head = format!("{head}[{}]", caps.join(", "));
        }
        if !args.is_empty() {
            head = format!("{head}({})", args.join(", "));
        }
        Some((c, head))
    }

    // ---------------------------------------------------------------- scheduling points

    /// Declares the scheduling-point productions' shared item `name` once (decision 3600):
    /// `Now`, a handler of `Ps` whose `once` or `linear` clause resumes; `wait`, a function
    /// installing `Now` and suspending on it; `Tn`, a handler of `Tq` whose `tail` clause reaches
    /// no scheduling point; `calm`, a function installing `Tn` and performing on it.
    fn helper(&mut self, name: &'static str) {
        if self.helpers.contains(&name) {
            return;
        }
        self.helpers.push(name);
        let item = match name {
            "Now" => {
                let (k, c) = [("once", "once"), ("once", "linear"), ("linear", "linear")]
                    [self.rng.weighted(&[2, 1, 1])];
                self.extra
                    .push(format!("effect Ps {{ {k} op pause() -> Unit; }}"));
                format!("handler Now for Ps {{ {c} pause() cont k {{ resume k(()) }} }}")
            }
            "wait" => {
                self.helper("Now");
                "fn wait() -> Unit { with w = Now { w.pause() } }".into()
            }
            "Tn" => {
                let body = ["()", "event(\"calm\")"][self.rng.below(2)];
                self.extra
                    .push("effect Tq { tail op tgo() -> Unit; }".into());
                format!("handler Tn for Tq {{ tail tgo() {{ {body} }} }}")
            }
            _ => {
                self.helper("Tn");
                "fn calm() -> Unit { with w = Tn { w.tgo() } }".into()
            }
        };
        self.extra.push(item);
    }

    /// A `Unit` expression that installs `Now` and suspends on it, inline or through `wait`: a
    /// scheduling point by itself (`Eff::sched` with a fixed cause), whatever S edge is left.
    fn pause_expr(&mut self) -> String {
        if self.rng.chance(0.5) {
            self.helper("Now");
            let w = self.fresh("w");
            format!("with {w} = Now {{ {w}.pause() }}")
        } else {
            self.helper("wait");
            "wait()".into()
        }
    }

    /// `pause_expr`'s neighbour: installs `Tn` and performs on it, inline or through `calm`,
    /// which reaches no scheduling point.
    fn calm_expr(&mut self) -> String {
        if self.rng.chance(0.5) {
            self.helper("Tn");
            let w = self.fresh("w");
            format!("with {w} = Tn {{ {w}.tgo() }}")
        } else {
            self.helper("calm");
            "calm()".into()
        }
    }

    /// Decision 3600 T2 (R1, R-Clause clause 9), now and then: a struct `D` whose
    /// capability-free glue installs a handler, `Now` suspending on it (a scheduling point by
    /// itself, which `Done`'s quiet answer bound refuses: R-Bound at the `with`) or `Tn` (no
    /// scheduling point: accepted), and `Done`, whose clause resumes, destroys the answer and
    /// halts through Δ_inst's `Fatal` (`answer_glue_stmt`).
    fn declare_answer_glue(&mut self) {
        if !self.rng.chance(0.04) {
            return;
        }
        self.answer_glue = true;
        let glue = if self.rng.chance(0.6) {
            self.pause_expr()
        } else {
            self.calm_expr()
        };
        self.extra
            .push(format!("struct D: destruct {{}} drop {{ {glue} }}"));
        let (k, c) = [("linear", "linear"), ("once", "once"), ("once", "linear")]
            [self.rng.weighted(&[2, 1, 1])];
        self.extra
            .push(format!("effect Qd {{ {k} op a() -> Unit; }}"));
        self.extra.push(format!(
            "handler Done[f: Fatal, al: Alloc] for Qd {{ {c} a() cont k {{ let r = resume k(()); \
             destroy r; f.fatal(\"done\") }} }}"
        ));
    }

    /// `main`'s last statement where `declare_answer_glue` declared `D`: a `D` as the body value
    /// of a `with` of `Done` given the root's `Fatal` and `Alloc`, mostly after a perform on
    /// it, and its `destroy` (`Done`'s clause halts the run after its own).
    fn answer_glue_stmt(&mut self, out: &mut Vec<String>) {
        let (d, h) = (self.fresh("x"), self.fresh("w"));
        let a = if self.rng.chance(0.8) {
            format!("{h}.a(); ")
        } else {
            String::new()
        };
        out.push(format!(
            "let {d} = with {h} = Done[rt{FATAL}, rt{ALLOC}] {{ {a}D {{}} }}; destroy {d};"
        ));
    }

    /// Decision 3600 T3 (R4, R-Bound), now and then: `pub fn hq[c: Qg quiet]`, performing on
    /// its `quiet` parameter, mostly a non-`pub` `fq` handing its own parameter to it (directly
    /// or through `Wrap`, so inference narrows it to `quiet`), and one or two handlers of `Qg`
    /// that `main` supplies to either (`sched_main`): one whose `tail` clause installs `Now`
    /// and suspends on it (R-Bound at the capability argument), one whose `tail` clause or
    /// `finally` resumes a queued continuation (here never queued: `n` is 0), or a quiet one.
    fn declare_quiet(&mut self) {
        if !self.rng.chance(0.04) {
            return;
        }
        self.extra
            .push("effect Qg { tail op go() -> Unit; }".into());
        let body = ["c.go()", "c.go(); c.go()", "event(\"q\"); c.go()"][self.rng.below(3)];
        self.extra
            .push(format!("pub fn hq[c: Qg quiet]() -> Unit {{ {body} }}"));
        let fwd = match self.rng.weighted(&[1, 2, 2]) {
            0 => false,
            1 => {
                self.extra.push("fn fq[m: Qg]() -> Unit { hq[m]() }".into());
                true
            }
            _ => {
                self.extra
                    .push("handler Wrap[m: Qg] for Qg { tail go() { m.go() } }".into());
                self.extra
                    .push("fn fq[m: Qg]() -> Unit { with s = Wrap[m] { hq[s]() } }".into());
                true
            }
        };
        let queue = "(mut q: Queue[Unit, once], mut n: Int)";
        let drive = "if self.n > 0 { self.n = 0; let k = pop(self.q); resume k(()) } else { () }";
        for i in 0..1 + self.rng.below(2) {
            let name = format!("Hq{i}");
            let (fields, clause, fin) = match self.rng.weighted(&[4, 2, 1, 2, 1]) {
                0 => ("", self.pause_expr(), ""),
                1 => (queue, drive.to_string(), " finally { drop_empty(self.q) }"),
                2 => (
                    queue,
                    "()".to_string(),
                    " finally { if self.n > 0 { let k = pop(self.q); resume k(()) } else { () }; \
                     drop_empty(self.q) }",
                ),
                3 => ("", "event(\"go\")".to_string(), ""),
                _ => ("", self.calm_expr(), ""),
            };
            self.extra.push(format!(
                "handler {name}{fields} for Qg {{ tail go() {{ {clause} }}{fin} }}"
            ));
            let args = if fields.is_empty() {
                ""
            } else {
                "(queue(), 0)"
            };
            let callee = if fwd && self.rng.chance(0.7) {
                "fq"
            } else {
                "hq"
            };
            let (z, m) = (self.fresh("z"), self.fresh("w"));
            self.sched_main.push(format!(
                "let {z} = {{ with {m} = {name}{args} {{ {callee}[{m}]() }} }};"
            ));
        }
    }

    /// Decision 3600 T4 (R3, R-Loan clause 5), now and then: `Hb`, mostly a `shared` handler,
    /// whose `tail` clause holds `&mut self.n` across a point that installs `Now` and suspends
    /// on it, inline or by a call of `wait` (R-Loan in a `shared` clause), or across one that
    /// reaches no scheduling point: installing `Tn`, or a call of `one`; now and then the
    /// borrow is last read before the point. `main` installs it and performs on it.
    fn declare_shared_hold(&mut self) {
        // A deref-only program's only `&mut` is a `match &mut` binder.
        if self.deref || !self.rng.chance(0.04) {
            return;
        }
        self.extra
            .push("effect Bp { tail op bump() -> Int; }".into());
        let point = match self.rng.weighted(&[4, 2, 1]) {
            0 => format!("{};", self.pause_expr()),
            1 => format!("{};", self.calm_expr()),
            _ => {
                self.extra.push("fn one() -> Int { 1 }".into());
                "let q = one();".into()
            }
        };
        let sh = if self.rng.chance(0.8) { " shared" } else { "" };
        // A `shared` clause borrows no `mut` field (R-SharedState clause 8): it reads `n` by
        // copy and stores it back across the point.
        let body = match (sh.is_empty(), self.rng.chance(0.8)) {
            (true, true) => format!("let p = &mut self.n; {point} *p = *p +% 1; *p"),
            (true, false) => format!("let p = &mut self.n; *p = *p +% 1; let v = *p; {point} v"),
            (false, true) => format!("let p = self.n; {point} self.n = p +% 1; self.n"),
            (false, false) => format!("let p = self.n +% 1; self.n = p; let v = self.n; {point} v"),
        };
        self.extra.push(format!(
            "handler Hb(mut n: Int) for Bp{sh} {{ tail bump() {{ {body} }} }}"
        ));
        let (z, c, n) = (self.fresh("z"), self.fresh("w"), self.rng.below(10));
        self.sched_main
            .push(format!("let {z} = with {c} = Hb({n}) {{ {c}.bump() }};"));
    }

    /// Decision 3600 T5 (R2, R-TypeBound clause 11), now and then: picks a user effect with a
    /// suspending op, and one of those ops, for `declare_sched_handler` (`sched_glue`), and
    /// mostly makes the struct's glue take a capability of that effect, on which it then
    /// mostly suspends, so that a generic call handed the handler's instance as a `drops` pool
    /// (`gcall_stmt`) meets decision 2863's view. Before the handlers and functions, which
    /// take the glue's effect into account.
    fn choose_sched_effect(&mut self) {
        let effs: Vec<usize> = (USER..self.effects.len())
            .filter(|&e| self.effects[e].ops.iter().any(|o| o.kind.suspends()))
            .collect();
        // A scheduling handler needs a generic function, which a deref-only program has not.
        if self.deref || effs.is_empty() || !self.rng.chance(0.1) {
            return;
        }
        let e = effs[self.rng.below(effs.len())];
        let ops = &self.effects[e].ops;
        let susp: Vec<usize> = (0..ops.len()).filter(|&o| ops[o].kind.suspends()).collect();
        let o = susp[self.rng.below(susp.len())];
        self.sched_glue = Some((e, o));
        if self.strukt.is_none_or(|s| s.0 == "destruct") && self.rng.chance(0.8) {
            self.strukt = Some(("destruct", Some(e)));
        }
    }

    /// The handler `choose_sched_effect` picked the effect of: no clause suspends (the
    /// suspending ops' are `tail`), but the clause of the chosen op starts at a scheduling
    /// point (`sched_stmt`), so its instances' `CapSig::sched` holds with no S edge; with a
    /// queue `q` of that op's continuations when that point drives one. A `destroy` inside a
    /// `with` of it (`destroy_param`) or a generic call handed its instance (`gcall_stmt`)
    /// mostly takes it where it may.
    fn declare_sched_handler(&mut self) {
        let Some((e, o)) = self.sched_glue else {
            return;
        };
        let ops = &self.effects[e].ops;
        let kinds: Vec<Kind> = (ops.iter())
            .map(|o| match o.kind {
                k if k.suspends() => Kind::Tail,
                k => k.clause_kinds()[0],
            })
            .collect();
        let queue = FieldTy::Queue(o, ops[o].kind);
        // Not resuming with a borrow, which would hand out a parameter's (R-HandOut).
        let drive = ops[o].ret != T::Ref && self.rng.chance(0.3);
        let mut caps: Caps = Vec::new();
        if kinds.contains(&Kind::Terminal) {
            caps.push(("df".into(), FATAL));
        }
        let mut fields = Vec::new();
        if drive {
            caps.push(("al".into(), ALLOC));
            fields.push(Field {
                name: "q".into(),
                ty: queue,
                mutable: true,
            });
        }
        self.handlers.push(Handler {
            name: format!("H{}", self.handlers.len()),
            effect: e,
            caps,
            fields,
            shared: false,
            kinds,
            finally: drive,
            schedules: Some((o, drive)),
        });
    }

    /// The statement the clause of op `o` of handler `h` starts with where `h` schedules with
    /// no suspending clause (`declare_sched_handler`): `Now` installed and suspended on, or
    /// (`drive`), on a `coin()`, a continuation popped from its queue `q` and resumed (not in
    /// tail position: Δ_inst's `Alloc` frames it). The queue is never filled, so that pop halts
    /// the run.
    fn sched_stmt(&mut self, h: usize, o: usize, drive: bool) -> String {
        if !drive {
            return format!("{};", self.pause_expr());
        }
        let t = self.effects[self.handlers[h].effect].ops[o].ret;
        let v = self.expr(t, 0);
        let k = self.fresh("k");
        format!("if coin() {{ let {k} = pop(self.q); resume {k}({v}); () }} else {{ () }};")
    }

    // ---------------------------------------------------------------- items

    /// Runs `f` as the code of a unit with locals `params`, capabilities `caps`, in the
    /// clauses or `finally` of `handler`, with `budget` deep expressions. A borrow leaving a
    /// function, clause or glue (`leaves`) may borrow none of its locals and only its `&Int`
    /// parameters; `main` hands no borrow out.
    fn unit_code(
        &mut self,
        (params, caps): (&Params, Caps),
        (handler, budget, leaves): (Option<usize>, u32, bool),
        f: impl FnOnce(&mut Self) -> String,
    ) -> String {
        let saved = (
            std::mem::take(&mut self.locals),
            std::mem::take(&mut self.scopes),
            std::mem::replace(&mut self.caps, caps),
            std::mem::replace(&mut self.handler, handler),
            std::mem::replace(&mut self.budget, budget),
            std::mem::replace(&mut self.floors, (usize::MAX, usize::MAX)),
            std::mem::replace(&mut self.exit_floor, leaves.then_some((0, params.len()))),
            std::mem::take(&mut self.lends),
            std::mem::take(&mut self.active),
        );
        for (n, t) in params {
            self.locals.push(Local::new(n.clone(), *t));
        }
        let s = f(self);
        (
            self.locals,
            self.scopes,
            self.caps,
            self.handler,
            self.budget,
            self.floors,
            self.exit_floor,
            self.lends,
            self.active,
        ) = saved;
        s
    }

    fn handler_item(&mut self, h: usize) -> String {
        let hd = &self.handlers[h];
        let e = hd.effect;
        let mut head = format!("handler {}", hd.name);
        if !hd.caps.is_empty() {
            let cs: Vec<String> = (hd.caps.iter())
                .map(|(n, e)| format!("{n}: {}", self.effects[*e].name))
                .collect();
            head = format!("{head}[{}]", cs.join(", "));
        }
        if !hd.fields.is_empty() {
            let fs: Vec<String> = (hd.fields.iter())
                .map(|f| {
                    let m = if f.mutable { "mut " } else { "" };
                    format!("{m}{}: {}", f.name, self.field_ty(h, f.ty))
                })
                .collect();
            head = format!("{head}({})", fs.join(", "));
        }
        let sh = if hd.shared { " shared" } else { "" };
        head = format!("{head} for {}{sh}", self.effects[e].name);
        let caps = hd.caps.clone();
        let mut clauses = Vec::new();
        for o in 0..self.effects[e].ops.len() {
            let kind = self.handlers[h].kinds[o];
            let op_name = self.effects[e].ops[o].name.clone();
            let ptys = self.effects[e].ops[o].params.clone();
            let ret = self.effects[e].ops[o].ret;
            let params: Vec<(String, T)> = (ptys.iter().enumerate())
                .map(|(i, &t)| (format!("p{i}"), t))
                .collect();
            let ps: Vec<String> = (params.iter())
                .map(|(n, t)| format!("{n}: {}", self.ty(*t)))
                .collect();
            let body = self.unit_code((&params, caps.clone()), (Some(h), 3, true), |g| {
                g.clause_body(h, o, kind, ret)
            });
            let cont = if kind.suspends() { " cont k" } else { "" };
            clauses.push(format!(
                "    {} {op_name}({}){cont} {body}",
                kind.word(),
                ps.join(", ")
            ));
        }
        let queues: Vec<(String, Kind, T)> = (self.handlers[h].fields.iter())
            .filter_map(|f| match f.ty {
                FieldTy::Queue(o, k) => Some((f.name.clone(), k, self.effects[e].ops[o].ret)),
                _ => None,
            })
            .collect();
        let boxes: Vec<(String, T)> = (self.handlers[h].fields.iter())
            .filter_map(|f| match f.ty {
                FieldTy::Box(t) => Some((f.name.clone(), t)),
                _ => None,
            })
            .collect();
        let fin = self.handlers[h].finally.then(|| {
            self.unit_code((&[], caps.clone()), (Some(h), 2, true), |g| {
                let mut out = Vec::new();
                // The handler's box is taken out of its field and destroyed (rarely left:
                // W-ExplicitDrop).
                for (f, t) in &boxes {
                    if g.rng.chance(0.97) {
                        let b = g.declare(*t);
                        out.push(format!("let {b} = self.{f};"));
                        let s = g.consume_box(g.locals.len() - 1);
                        out.push(s);
                    }
                }
                // A scheduling handler's queue is never filled (no clause suspends): dropped.
                let drains = g.handlers[h].schedules.is_none();
                for (q, k, t) in queues.iter().filter(|_| drains) {
                    let kk = g.fresh("k");
                    out.push(format!("let {kk} = pop(self.{q});"));
                    if *k == Kind::Once && g.rng.chance(0.3) {
                        out.push(format!("cancel {kk};"));
                    } else {
                        let v = g.expr(*t, 0);
                        out.push(format!("resume {kk}({v});"));
                    }
                }
                for (q, ..) in &queues {
                    out.push(format!("drop_empty(self.{q});"));
                }
                if g.rng.chance(0.5) {
                    let u = g.unit(1);
                    out.push(format!("{u};"));
                }
                out.push("()".into());
                format!("    finally {{ {} }}", out.join(" "))
            })
        });
        let mut s = format!("{head} {{\n{}\n", clauses.join("\n"));
        if let Some(f) = fin {
            s.push_str(&f);
            s.push('\n');
        }
        s.push('}');
        s
    }

    /// A clause body: the op result for a clause that returns to its perform site, else the
    /// `with`'s `Int` answer.
    fn clause_body(&mut self, h: usize, o: usize, kind: Kind, ret: T) -> String {
        // An op result leaving the clause borrows none of its locals, only its parameters.
        let nparams = self.locals.len();
        let pre = {
            let mut out = Vec::new();
            if let Some((so, drive)) = self.handlers[h].schedules
                && so == o
            {
                let s = self.sched_stmt(h, o, drive);
                out.push(s);
            }
            for _ in 0..self.rng.below(2) {
                self.stmt(&mut out, 1);
            }
            out
        };
        let value = |g: &mut Self| {
            let floors = std::mem::replace(&mut g.floors, (0, nparams));
            let v = match ret {
                T::Never => g.int(1),
                t => g.expr(t, 1),
            };
            g.floors = floors;
            v
        };
        // The boxes left are destroyed before the tail (`pop_scope_all`), which so uses none.
        let hidden: Vec<usize> = (0..self.locals.len())
            .filter(|&i| matches!(self.locals[i].ty, T::Boxed(_) | T::RBox(..)))
            .filter(|&i| !self.locals[i].gone)
            .collect();
        for &i in &hidden {
            self.locals[i].gone = true;
        }
        let tail = match kind {
            Kind::Tail => value(self),
            Kind::Fallible => {
                if self.rng.chance(0.5) {
                    let a = self.int(0);
                    let v = value(self);
                    format!("if coin() {{ abort({a}) }} else {{ {v} }}")
                } else {
                    value(self)
                }
            }
            Kind::Raise => self.int(1),
            Kind::Terminal => match self.cap_of(FATAL) {
                Some(f) => format!("{f}.fatal(\"t\")"),
                None => self.int(0),
            },
            Kind::Linear | Kind::Once => {
                let queue = (self.handlers[h].fields.iter())
                    .find(|f| f.ty == FieldTy::Queue(o, kind))
                    .map(|f| f.name.clone());
                match (queue, self.rng.below(4)) {
                    (Some(q), 0 | 1) => format!("push(self.{q}, k); {}", self.int(0)),
                    (_, 2) if kind == Kind::Once => format!("cancel k; {}", self.int(0)),
                    // Resuming outside the tail takes the frame from Δ_inst's `Alloc`; without
                    // one it is R-FrameAlloc: rarely then.
                    (_, 3)
                        if self.rng.chance(
                            if self.handlers[h].caps.iter().any(|c| c.1 == ALLOC) {
                                0.8
                            } else {
                                0.15
                            },
                        ) =>
                    {
                        let v = value(self);
                        let r = self.fresh("y");
                        format!("let {r} = resume k({v}); {r} +% {}", self.int(0))
                    }
                    _ => {
                        let v = value(self);
                        format!("resume k({v})")
                    }
                }
            }
        };
        for &i in &hidden {
            self.locals[i].gone = false;
        }
        let mut out = pre;
        let mut ends = Vec::new();
        self.pop_scope_all(&mut ends);
        out.push(tail);
        if !ends.is_empty() {
            // Structs a clause made are consumed before it hands its value out.
            let last = out.pop().unwrap_or_default();
            out.extend(ends);
            out.push(last);
        }
        format!("{{ {} }}", out.join(" "))
    }

    /// Consumes every struct local left in the code unit.
    fn pop_scope_all(&mut self, out: &mut Vec<String>) {
        for i in 0..self.locals.len() {
            let owed = matches!(
                self.locals[i].ty,
                T::Strukt | T::Rec | T::Boxed(_) | T::RBox(..)
            );
            if owed && !self.locals[i].gone {
                let s = self.consume(i);
                out.push(s);
            }
        }
    }

    /// A generic `fn`'s body: statements over its values (`param_stmt`, generic calls), held
    /// across performs and calls that may abort (W-ExplicitDrop where one is unguarded), then
    /// the values and structs left consumed, the last made first, and the result: the
    /// parameter value it returns (`keep`), an `Int` or `Unit`.
    fn generic_body(&mut self, ret: T) -> String {
        self.exit_floor = None;
        self.keep = match ret {
            T::Param(_) | T::Boxed(_) => {
                let ids: Vec<usize> = (0..self.locals.len())
                    .filter(|&i| self.locals[i].ty == ret)
                    .collect();
                self.pick_idx(ids.len()).map(|j| ids[j])
            }
            _ => None,
        };
        // An `Int` that outlives every block of the body, to borrow (as `main`'s).
        let v = self.rng.below(10);
        let x = self.declare(T::Int);
        let mut out = vec![format!("let {x} = {v};")];
        for _ in 0..self.rng.below(4) {
            self.stmt(&mut out, 2);
        }
        for i in (0..self.locals.len()).rev() {
            if self.owed(i) && self.rng.chance(0.99) {
                let s = self.consume(i);
                out.push(s);
            }
        }
        let tail = match self.keep.take() {
            Some(i) => self.locals[i].name.clone(),
            None => self.expr(ret, 1),
        };
        out.push(tail);
        format!("{{ {} }}", out.join(" "))
    }

    fn func_item(&mut self, f: usize) -> String {
        let fd = &self.funcs[f];
        let name = fd.name.clone();
        let tps = fd.tps.clone();
        let caps = fd.caps.clone();
        let params = fd.params.clone();
        let ret = fd.ret;
        let pubkw = if caps.is_empty() && self.rng.chance(0.2) {
            "pub "
        } else {
            ""
        };
        let tl = if tps.is_empty() {
            String::new()
        } else {
            let ts: Vec<String> = (tps.iter().enumerate())
                .map(|(k, b)| self.tparam(k, b, &caps))
                .collect();
            format!("<{}>", ts.join(", "))
        };
        let cs: Vec<String> = (caps.iter())
            .map(|(n, e)| format!("{n}: {}", self.effects[*e].name))
            .collect();
        let ps: Vec<String> = (params.iter())
            .map(|(n, t)| format!("{n}: {}", self.ty(*t)))
            .collect();
        let capl = if cs.is_empty() {
            String::new()
        } else {
            format!("[{}]", cs.join(", "))
        };
        self.callable = f;
        self.reach = 0;
        self.tps = tps;
        self.gcaps = caps.clone();
        // A box `fn` hands its box parameter back, or consumes what it holds, as a generic one.
        let boxy = matches!(ret, T::Boxed(_)) || params.iter().any(|p| matches!(p.1, T::Boxed(_)));
        let body = self.unit_code((&params, caps), (None, 4, true), |g| {
            if g.tps.is_empty() && !boxy {
                g.block(ret, 2)
            } else {
                g.generic_body(ret)
            }
        });
        self.funcs[f].reach = self.reach;
        self.tps.clear();
        self.gcaps.clear();
        format!(
            "{pubkw}fn {name}{tl}{capl}({}) -> {} {body}",
            ps.join(", "),
            self.ty(ret)
        )
    }

    /// Decision 82's kernel (K1, K1′, K2; decision 7720), self-contained (its items go to
    /// `extra`, its statement is a block of `main`'s), now and then, outside deref-only
    /// programs: an `&mut Int` held in a `copy` struct `KC { r: &mut Int, v: Int }` that a `Gen`
    /// node's payload or a `Ref` target (both through the root's `Alloc`, with no user
    /// allocator; the `Gen` node with no `home` field) or a `shared` clause's state holds,
    /// written through (`*(*[pa] g).r = 5`, `*h.r = 5`, `*self.h.r = 5`: K1), copied
    /// out (`gen_get[pa](g)`, `*[pa] g`, `*h`, `self.h`: K1's copy-out) or `&mut`-borrowed
    /// (`&mut (*[pa] g).r`, `&mut h.r`, `&mut self.h`: K1′; `&mut h.v`: K2), each W-Type; or,
    /// half the time, the accepted twin, which writes `v` in place and reads through the
    /// `&mut`, or, of the state, an exclusive receiver doing all three. `main` calls it after
    /// every other draw, so a seed's program is the one it was before this row plus, when the
    /// row is drawn, its items and block.
    fn kernel_handle_stmt(&mut self, out: &mut Vec<String>) {
        if self.deref || !self.rng.chance(0.12) {
            return;
        }
        // An owner only where no user allocator is (decision 3782 keeps an owner beside one
        // outside the fragment), and a pool only beside no `home` field (`home_stmt`), which
        // the fragment leaves outside too.
        let al = (self.caps.iter())
            .find(|c| c.1 == ALLOC && self.allocs.is_empty())
            .map(|c| c.0.clone());
        // Gen node, Ref target, `shared` clause's state; the first two need the `Alloc`.
        let holder = match (&al, self.homed) {
            (None, _) => 2,
            (Some(_), true) => 1 + self.rng.below(2),
            (Some(_), false) => self.rng.below(3),
        };
        // Write through, copy out, `&mut` borrow, the accepted twin.
        let op = self.rng.weighted(&[1, 1, 1, 3]);
        let k = self.fresh("");
        let kc = format!("KC{k}");
        self.extra.push(format!(
            "struct {kc}: forget copy {{ r: &mut Int, v: Int }}"
        ));
        let (n, y, c) = (self.fresh("kn"), self.fresh("ky"), self.fresh("kc"));
        let lit = format!("{kc} {{ r: &mut {n}, v: 1 }}");
        let mut s = vec![format!("let {n} = 0;")];
        match (holder, al) {
            (0, Some(al)) => {
                let (kp, p, g, pa) = (
                    format!("KP{k}"),
                    self.fresh("kp"),
                    self.fresh("kg"),
                    self.fresh("kpa"),
                );
                self.extra.push(format!(
                    "handler {kp} for Panic {{ raise panic(m: Str) {{ 0 }} }}"
                ));
                let node = format!("(*[{pa}] {g})");
                let body = match op {
                    0 => format!("*{node}.r = 5; 0"),
                    1 => {
                        let src = if self.rng.chance(0.5) {
                            format!("gen_get[{pa}]({g})")
                        } else {
                            format!("*[{pa}] {g}")
                        };
                        format!("let {c}: {kc} = {src}; {c}.v")
                    }
                    2 => format!("let {c} = &mut {node}.r; 0"),
                    _ => format!("{node}.v = 5; *{node}.r +% {node}.v"),
                };
                s.push(format!(
                    "let {p} = pool[{al}](); let {g} = gen_new({p}, {lit}); let {y} = with {pa} = {kp} {{ {body} }}; destroy {p};"
                ));
            }
            (1, Some(al)) => {
                let (a, h) = (self.fresh("ka"), self.fresh("kh"));
                s.push(format!(
                    "let {a} = arena[{al}](); let {h} = alloc_ref({a}, {lit});"
                ));
                s.push(match op {
                    0 => format!("*{h}.r = 5;"),
                    1 => format!("let {c}: {kc} = *{h};"),
                    2 if self.rng.chance(0.5) => format!("let {c} = &mut {h}.r;"),
                    2 => format!("let {c} = &mut {h}.v;"),
                    _ => format!("{h}.v = 5; let {y} = *{h}.r +% {h}.v;"),
                });
            }
            _ => {
                let (ke, kh, go, w) = (
                    format!("KE{k}"),
                    format!("KH{k}"),
                    self.fresh("kgo"),
                    self.fresh("kw"),
                );
                self.extra
                    .push(format!("effect {ke} {{ tail op {go}() -> Int; }}"));
                let (sh, body) = match op {
                    0 => (" shared", "*self.h.r = 5; 0".to_string()),
                    1 => (" shared", format!("let {c}: {kc} = self.h; {c}.v")),
                    2 => (" shared", format!("let {c} = &mut self.h; 0")),
                    _ if self.rng.chance(0.5) => {
                        (" shared", "self.h.v = 5; *self.h.r +% self.h.v".to_string())
                    }
                    _ => {
                        let m = self.fresh("km");
                        let all = format!(
                            "*self.h.r = 5; let {c}: {kc} = self.h; let {m} = &mut self.h; 0"
                        );
                        ("", all)
                    }
                };
                self.extra.push(format!(
                    "handler {kh}(mut h: {kc}) for {ke}{sh} {{ tail {go}() {{ {body} }} }}"
                ));
                s.push(format!(
                    "let {y} = with {w} = {kh}({lit}) {{ {w}.{go}() }};"
                ));
            }
        }
        out.push(format!("{{ {} () }};", s.join(" ")));
    }

    /// W-Type clause 21 (owned cells, decision 7750), self-contained as `kernel_handle_stmt`
    /// and drawn after it, now and then, outside deref-only programs: a `shared` clause's state
    /// `h` of a type owning storage (a struct with drop glue `KO { v: Int }`; with the root's
    /// `Alloc` and no user allocator, a `Box[heap] KN` or a struct `KS { bx: Box[heap] KN, v:
    /// Int }` holding one), lent `&mut` to a callee (`ko(&mut self.h)`) or by `let`, W-Type; or
    /// the accepted twin: its `Int` field read by copy and stored back (R-SharedState clause 8
    /// refuses its lend), a shared borrow to a callee (`kr(&self.h)`, `h` not `mut`), the lend
    /// under an exclusive receiver or in `finally`, or any of
    /// them of a linear struct `KL { v: Int }`, which owns no storage. Only the state reaches
    /// the clause inside the fragment: an `&mut` into a `Ref` target is clause 20's already,
    /// and a built-in's write operand (`replace`) is outside. Drawn last, so a seed's program
    /// is the one it was before this row plus, when the row is drawn, its items and block.
    fn kernel_owned_stmt(&mut self, out: &mut Vec<String>) {
        if self.deref || !self.rng.chance(0.12) {
            return;
        }
        // A box only where no user allocator is, as `kernel_handle_stmt`'s owners.
        let al = (self.caps.iter())
            .find(|c| c.1 == ALLOC && self.allocs.is_empty())
            .map(|c| c.0.clone());
        // Glue struct, box, struct holding a box (the last two need the `Alloc`), linear.
        let kind = match &al {
            None if self.rng.chance(0.2) => 3,
            None => 0,
            Some(_) => self.rng.weighted(&[3, 3, 3, 1]),
        };
        // `&mut` to a callee, `&mut` by `let`; the twins: `Int` field, shared borrow,
        // exclusive receiver, `finally`.
        let op = self.rng.weighted(&[3, 3, 2, 2, 1, 1]);
        let k = self.fresh("");
        let (ke, kh, ko, kr) = (
            format!("KE{k}"),
            format!("KH{k}"),
            format!("ko{k}"),
            format!("kr{k}"),
        );
        let (go, w, y, c, x) = (
            self.fresh("kgo"),
            self.fresh("kw"),
            self.fresh("ky"),
            self.fresh("kc"),
            self.fresh("kx"),
        );
        let ka = self.fresh("ka");
        // The state's type, its value, the handler's capability list and its arguments, and
        // how `finally` consumes `x`.
        let (ty, val, caps, args, consume) = match (kind, &al) {
            (1 | 2, Some(al)) => {
                let kn = format!("KN{k}");
                self.extra.push(format!("struct {kn}: forget {{ v: Int }}"));
                let bx = format!("new[{al}] {kn} {{ v: 1 }}");
                let (ty, val) = if kind == 1 {
                    (format!("Box[heap] {kn}"), bx)
                } else {
                    let ks = format!("KS{k}");
                    self.extra.push(format!(
                        "struct {ks}: destruct {{ bx: Box[heap] {kn}, v: Int }}"
                    ));
                    (ks.clone(), format!("{ks} {{ bx: {bx}, v: 1 }}"))
                };
                let caps = format!("[{ka}: Alloc[heap]]");
                (
                    ty,
                    val,
                    caps,
                    format!("[{al}]"),
                    format!("destroy[{ka}] {x}"),
                )
            }
            (3, _) => {
                let kl = format!("KL{k}");
                self.extra.push(format!("struct {kl}: linear {{ v: Int }}"));
                let val = format!("{kl} {{ v: 1 }}");
                (
                    kl,
                    val,
                    String::new(),
                    String::new(),
                    format!("discard {x}"),
                )
            }
            _ => {
                let kg = format!("KO{k}");
                self.extra.push(format!(
                    "struct {kg}: destruct {{ v: Int }} drop {{ event(\"ko\") }}"
                ));
                let val = format!("{kg} {{ v: 1 }}");
                (
                    kg,
                    val,
                    String::new(),
                    String::new(),
                    format!("destroy {x}"),
                )
            }
        };
        self.extra
            .push(format!("fn {ko}(b: &mut {ty}) -> Int {{ b.v }}"));
        self.extra
            .push(format!("fn {kr}(b: &{ty}) -> Int {{ b.v }}"));
        self.extra
            .push(format!("effect {ke} {{ tail op {go}() -> Int; }}"));
        let lend = format!("{ko}(&mut self.h)");
        // Under a `shared` receiver the twins borrow no `mut` field (R-SharedState clause 8):
        // the `Int` field is read by copy and stored back, and the shared borrow is of `h`
        // declared without `mut`.
        let (sh, body, fin) = match op {
            0 => (" shared", lend, String::new()),
            1 => (
                " shared",
                format!("let {c} = &mut self.h; {c}.v"),
                String::new(),
            ),
            2 => (
                " shared",
                format!("let {c} = self.h.v; self.h.v = {c} +% 1; {c}"),
                String::new(),
            ),
            3 => (" shared", format!("{kr}(&self.h)"), String::new()),
            4 => ("", lend, String::new()),
            _ => (" shared", "0".to_string(), format!("let {c} = {lend}; ")),
        };
        let m = if op == 3 { "" } else { "mut " };
        self.extra.push(format!(
            "handler {kh}{caps}({m}h: {ty}) for {ke}{sh} {{ tail {go}() {{ {body} }} finally {{ {fin}let {x} = self.h; {consume} }} }}"
        ));
        out.push(format!(
            "{{ let {y} = with {w} = {kh}{args}({val}) {{ {w}.{go}() }}; () }};"
        ));
    }

    /// The state-lend kernel (K4, design decision 84 [from Rust: a reborrow through
    /// `&'a mut &'b mut T` lives for `'a`]), self-contained (its items go to `extra`, its
    /// statement is a block of `main`'s), now and then, outside deref-only programs: a handler
    /// `KLH(mut h: &mut Int)` whose `tail` op returns `&*self.h`, a reborrow through the state's
    /// `&mut`, which borrows the state (R-Loan clause 3), its result used past the `with` or past
    /// another op of the same instance, each rejected; or, half the time, an accepted twin: the
    /// result dropped before the instance's next use, or the state `&Int`, past whose `&` the
    /// reborrow keeps the referent's origins. `main` calls it after every other draw,
    /// `kernel_handle_stmt` and `kernel_owned_stmt` included, so a seed's program is the one it
    /// was before this row plus, when the row is drawn, its items and block.
    fn kernel_state_lend_stmt(&mut self, out: &mut Vec<String>) {
        if self.deref || !self.rng.chance(0.12) {
            return;
        }
        // Past the `with`, past another op, the result dropped first, the state `&Int`.
        let op = self.rng.weighted(&[1, 1, 1, 1]);
        let past_with = match op {
            0 => true,
            3 => self.rng.chance(0.5),
            _ => false,
        };
        let k = self.fresh("");
        let (ke, kh, go) = (format!("KLE{k}"), format!("KLH{k}"), self.fresh("klgo"));
        let (n, y, w) = (self.fresh("ln"), self.fresh("ly"), self.fresh("lw"));
        let (p, q, v) = (self.fresh("lp"), self.fresh("lq"), self.fresh("lv"));
        let (field, arg) = match op {
            3 => ("h: &Int", format!("&{n}")),
            _ => ("mut h: &mut Int", format!("&mut {n}")),
        };
        self.extra
            .push(format!("effect {ke} {{ tail op {go}() -> &Int; }}"));
        self.extra.push(format!(
            "handler {kh}({field}) for {ke} {{ tail {go}() {{ &*self.h }} }}"
        ));
        let s = match op {
            _ if past_with => {
                format!("let {p} = with {w} = {kh}({arg}) {{ {w}.{go}() }}; let {y} = *{p};")
            }
            2 => format!(
                "let {y} = with {w} = {kh}({arg}) {{ let {p} = {w}.{go}(); let {v} = *{p}; let {q} = {w}.{go}(); {v} +% *{q} }};"
            ),
            _ => format!(
                "let {y} = with {w} = {kh}({arg}) {{ let {p} = {w}.{go}(); let {q} = {w}.{go}(); *{p} +% *{q} }};"
            ),
        };
        out.push(format!("{{ let {n} = 0; {s} () }};"));
    }

    /// S6 R6b, self-contained (its items go to `extra`, its statement is a block of `main`'s):
    /// a homed struct `HL` holding `Ref[home] HP`, placed by `alloc_ref` in an arena, its field
    /// read and stored (now and then from another arena: R-Home); a struct `HB` holding
    /// `Box[home] HP`, built with `new` and destroyed (now and then left or destroyed twice);
    /// a `fn` with a region parameter and an `Alloc[heap]` returning or freeing a `Box[heap]`
    /// (now and then indexed by an unbound region: W-Name). Needs the root's `Alloc`.
    fn home_stmt(&mut self, out: &mut Vec<String>) {
        let Some(al) = (self.caps.iter())
            .find(|c| c.1 == ALLOC)
            .map(|c| c.0.clone())
        else {
            return;
        };
        let k = self.fresh("");
        let (hp, hl, hb) = (format!("HP{k}"), format!("HL{k}"), format!("HB{k}"));
        self.extra.push(format!("struct {hp}: forget {{ v: Int }}"));
        let mut s = Vec::new();
        // An arena only where no user allocator can be (R7's are in programs with boxes and no
        // owner, and an owner beside one stays outside).
        if (self.owners || !self.boxes) && self.rng.chance(0.6) {
            self.homed = true;
            self.extra.push(format!(
                "struct {hl}: forget {{ to: Ref[home] {hp}, n: Int }}"
            ));
            let (a, h) = (self.fresh("ha"), self.fresh("h"));
            s.push(format!("let {a} = arena[{al}]();"));
            s.push(format!(
                "let {h} = alloc_ref({a}, {hl} {{ to: alloc_ref({a}, {hp} {{ v: 1 }}), n: 2 }});"
            ));
            match self.rng.weighted(&[3, 1, 1]) {
                0 => s.push(format!("{h}.to = alloc_ref({a}, {hp} {{ v: 3 }});")),
                1 => {
                    let b = self.fresh("hb");
                    s.push(format!(
                        "{{ let {b} = arena[{al}](); {h}.to = alloc_ref({b}, {hp} {{ v: 4 }}); () }};"
                    ));
                }
                _ => {}
            }
            let n = self.fresh("hn");
            s.push(format!("let {n} = {h}.to.v +% {h}.n;"));
        }
        if self.rng.chance(0.6) {
            let destr = if self.rng.chance(0.9) {
                "destruct"
            } else {
                "forget"
            };
            self.homed = true;
            self.extra
                .push(format!("struct {hb}: {destr} {{ b: Box[home] {hp} }}"));
            let (w, n) = (self.fresh("hw"), self.fresh("hn"));
            s.push(format!(
                "let {w} = {hb} {{ b: new[{al}] {hp} {{ v: 5 }} }};"
            ));
            s.push(format!("let {n} = {w}.b.v;"));
            match self.rng.weighted(&[6, 1, 1]) {
                0 => s.push(format!("destroy {w};")),
                1 => s.push(format!("destroy {w}; destroy {w};")),
                _ => {}
            }
        }
        if self.rng.chance(0.5) {
            let f = format!("hf{k}");
            let r = if self.rng.chance(0.9) { "heap" } else { "q" };
            let keep = self.rng.chance(0.5);
            if keep {
                self.extra.push(format!(
                    "fn {f}<r: region>[c: Alloc[{r}]](x: Int) -> Box[heap] {hp} {{ new[c] {hp} {{ v: x }} }}"
                ));
                let (b, n) = (self.fresh("hx"), self.fresh("hn"));
                s.push(format!("let {b} = {f}[{al}](1);"));
                s.push(format!("let {n} = {b}.v;"));
                if self.rng.chance(0.85) {
                    s.push(format!("destroy {b};"));
                }
            } else {
                self.extra.push(format!(
                    "fn {f}<r: region>[c: Alloc[{r}]](x: Int) -> Int {{ let b = new[c] {hp} {{ v: x }}; let n = b.v; destroy b; n }}"
                ));
                let n = self.fresh("hn");
                s.push(format!("let {n} = {f}[{al}](1);"));
            }
        }
        out.push(format!("{{ {} () }};", s.join(" ")));
    }

    fn program(&mut self) -> String {
        self.deref = self.rng.chance(1.0 / 6.0);
        self.boxes = !self.deref && self.rng.chance(0.7);
        self.owners = !self.deref && self.rng.chance(0.4);
        self.declare_effects();
        self.declare_types();
        self.choose_sched_effect();
        self.declare_box_ops();
        self.declare_handlers();
        self.declare_allocs();
        self.declare_sched_handler();
        self.declare_funcs();
        self.declare_answer_glue();
        self.declare_quiet();
        self.declare_shared_hold();
        let mut items = Vec::new();
        for e in &self.effects {
            if e.prelude {
                continue;
            }
            let ops: Vec<String> = (e.ops.iter())
                .map(|o| {
                    let ps: Vec<String> = (o.params.iter().enumerate())
                        .map(|(i, &t)| format!("p{i}: {}", self.ty(t)))
                        .collect();
                    format!(
                        "{} op {}({}) -> {};",
                        o.kind.word(),
                        o.name,
                        ps.join(", "),
                        self.ty(o.ret)
                    )
                })
                .collect();
            items.push(format!("effect {} {{ {} }}", e.name, ops.join(" ")));
        }
        if !self.variants.is_empty() {
            let vs: Vec<String> = (self.variants.iter())
                .map(|(n, p)| match p {
                    None => n.clone(),
                    Some(t) => format!("{n}({})", self.ty(*t)),
                })
                .collect();
            let copy = if self.enum_copy { " copy" } else { "" };
            items.push(format!("enum N: forget{copy} {{ {} }}", vs.join(", ")));
        }
        if let Some((destr, glue)) = self.strukt {
            let s = match glue {
                Some(e) => {
                    let caps = vec![("dc".to_string(), e)];
                    let body = self.unit_code((&[], caps), (None, 0, true), |g| {
                        // Mostly a suspension on the scheduling handler's op (`sched_glue`).
                        let susp = match g.sched_glue {
                            Some((se, o)) if se == e && g.rng.chance(0.8) => g
                                .perform_on(0, o, 1)
                                .map(|p| match g.effects[e].ops[o].ret {
                                    T::Unit => p,
                                    _ => format!("let {} = {p}; ()", g.fresh("y")),
                                }),
                            _ => None,
                        };
                        let u = susp
                            .or_else(|| g.perform(T::Unit, 1))
                            .unwrap_or_else(|| "event(\"drop\")".into());
                        format!("{{ {u} }}")
                    });
                    format!(
                        "struct S: {destr} {{}} drop[dc: {}] {body}",
                        self.effects[e].name
                    )
                }
                None if destr == "destruct" => {
                    format!("struct S: {destr} {{}} drop {{ event(\"drop\") }}")
                }
                None => format!("struct S: {destr} {{}}"),
            };
            items.push(s);
        }
        if let Some(r) = &self.rec {
            let fs: Vec<String> = (r.fields.iter())
                .map(|(f, t)| format!("{f}: {}", self.ty(*t)))
                .collect();
            let copy = if r.copy { " copy" } else { "" };
            let head = format!("struct R: {}{copy} {{ {} }}", r.destr, fs.join(", "));
            let glue = r.glue;
            let caps: Caps = glue
                .flatten()
                .map(|e| ("dr".into(), e))
                .into_iter()
                .collect();
            let s = match glue {
                None => head,
                Some(g) => {
                    let body = self.unit_code((&[], caps), (None, 0, true), |g| g.rec_glue());
                    match g {
                        None => format!("{head} drop {body}"),
                        Some(e) => format!("{head} drop[dr: {}] {body}", self.effects[e].name),
                    }
                }
            };
            items.push(s);
        }
        if self.owners {
            self.owner_items(&mut items);
        }
        for f in 0..self.funcs.len() {
            let s = self.func_item(f);
            items.push(s);
        }
        self.callable = self.funcs.len();
        for h in 0..self.handlers.len() {
            let s = self.handler_item(h);
            items.push(s);
        }
        // The root's `Alloc` more often: a handler's frame `Alloc` comes from it, `new`, and
        // `arena`. `Done` takes the root's `Fatal` and `Alloc` (`answer_glue_stmt`).
        let alloc = if self.boxes || self.owners { 0.97 } else { 0.8 };
        let root: Caps = (0..USER)
            .filter(|&i| {
                (self.answer_glue && matches!(i, FATAL | ALLOC))
                    || self.rng.chance(if i == ALLOC { alloc } else { 0.5 })
            })
            .map(|i| (format!("rt{i}"), i))
            .collect();
        let rs: Vec<String> = (root.iter())
            .map(|(n, e)| format!("{n}: {}", self.effects[*e].name))
            .collect();
        let budget = 6 + self.rng.below(10) as u32;
        self.main = true;
        let body = self.unit_code((&[], root), (None, budget, false), |g| {
            g.push_scope();
            let mut out = Vec::new();
            // Two locals that outlive every block of `main`, to borrow.
            for _ in 0..2 {
                let v = g.rng.below(10);
                let x = g.declare(T::Int);
                out.push(format!("let {x} = {v};"));
            }
            // A deref-only program's `match &mut` of a fresh enum local, most of the time.
            if g.deref && !g.variants.is_empty() && g.rng.chance(0.8) {
                g.held(&mut out, |g, out| {
                    let v = g.variant(2);
                    let e = g.declare(T::Enum);
                    out.push(format!("let {e} = {v};"));
                });
                g.held(&mut out, |g, out| {
                    if let Some(m) = g.matching(3, true) {
                        let x = g.declare(T::Int);
                        out.push(format!("let {x} = {m};"));
                    }
                });
            }
            // An instantiation of a generic function, if there is one, most of the time.
            let p = if g.sched_glue.is_some() { 0.95 } else { 0.7 };
            if g.funcs.iter().any(|f| !f.tps.is_empty()) && g.rng.chance(p) {
                g.held(&mut out, |g, out| g.gcall_stmt(out, 3));
            }
            // A box statement, in a program with boxes, most of the time.
            if g.boxes && g.rng.chance(0.7) {
                g.held(&mut out, |g, out| g.box_stmt(out, 3));
            }
            // A box statement inside a user allocator's `with`, in a program with them.
            if !g.allocs.is_empty() && g.rng.chance(0.85) {
                g.held(&mut out, |g, out| g.alloc_stmt(out, 2));
            }
            // An owner and a region statement, in a program with owners, most of the time.
            if g.owners && g.rng.chance(0.75) {
                if let Some(s) = g.new_owner() {
                    out.push(s);
                }
                if g.rng.chance(0.7) {
                    g.held(&mut out, |g, out| g.region_stmt(out, 3));
                }
            }
            // Homes, boxes in fields, `Box[heap]` and indexed capabilities outside `main`, and
            // region parameters (S6 R6b), now and then.
            if !g.deref && g.rng.chance(0.3) {
                g.home_stmt(&mut out);
            }
            let n = 2 + g.rng.below(5);
            for _ in 0..n {
                g.stmt(&mut out, 3);
            }
            out.append(&mut g.sched_main);
            if g.answer_glue {
                g.answer_glue_stmt(&mut out);
            }
            let tail = g.int(1);
            let x = g.fresh("res");
            out.push(format!("let {x} = {tail};"));
            g.pop_scope(&mut out);
            // Decision 82's kernel and its owned cells, now and then: last of every draw
            // (`kernel_handle_stmt`, `kernel_owned_stmt`), then design decision 84's
            // (`kernel_state_lend_stmt`).
            g.kernel_handle_stmt(&mut out);
            g.kernel_owned_stmt(&mut out);
            g.kernel_state_lend_stmt(&mut out);
            out.push(x);
            format!("{{\n    {}\n}}", out.join("\n    "))
        });
        self.main = false;
        items.append(&mut self.extra);
        items.push(format!("fn main[{}]() -> Int {body}", rs.join(", ")));
        let mut src = items.join("\n");
        src.push('\n');
        src
    }
}

/// Generates one program inside the kernel model's fragment, every decision drawn from `src`.
pub fn generate_kernel<S: Source>(src: S) -> String {
    let mut g = Gen {
        rng: src,
        effects: Vec::new(),
        handlers: Vec::new(),
        funcs: Vec::new(),
        variants: Vec::new(),
        enum_copy: false,
        strukt: None,
        rec: None,
        locals: Vec::new(),
        scopes: Vec::new(),
        caps: Vec::new(),
        handler: None,
        callable: 0,
        reach: 0,
        fresh: 0,
        budget: 12,
        floors: (usize::MAX, usize::MAX),
        exit_floor: None,
        lends: Vec::new(),
        tps: Vec::new(),
        gcaps: Vec::new(),
        keep: None,
        boxes: false,
        main: false,
        owners: false,
        ownref: false,
        allocs: Vec::new(),
        regions: Vec::new(),
        active: Vec::new(),
        want_region: false,
        deref: false,
        homed: false,
        extra: Vec::new(),
        helpers: Vec::new(),
        answer_glue: false,
        sched_main: Vec::new(),
        sched_glue: None,
    };
    crate::common::unused::drop_unused_caps(g.program())
}
