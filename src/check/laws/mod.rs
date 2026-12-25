//! Semilattice laws of the checker's joins: branch joins and fixpoints are order-independent
//! only if these hold (decisions 59 and 64, design Principle 5).

use super::*;
use droprow::DropRow;

use hegel::TestCase;
use hegel::generators as gs;

fn at(line: u32) -> Span {
    Span {
        lo: line,
        hi: line,
        ..Span::default()
    }
}

fn levels() -> Vec<Level> {
    let l0 = Level::default();
    vec![OUTER, l0, l0.inner(), l0.inner().inner()]
}

// ---------------------------------------------------------------------------------------------
// `join_ty`

fn named(n: &str) -> Ty {
    Ty::Named(n.into(), None, Vec::new())
}

/// Mutual `same`: the equivalence the checker's type comparisons see. It ignores declared
/// `fn` envelopes, which R-Envelope checks, not the type join.
fn equiv(a: &Ty, b: &Ty) -> bool {
    a.same(b) && b.same(a)
}

/// A type constructor around a smaller type.
#[derive(Clone, Copy, Debug)]
enum Wrap {
    Borrow(Mutability),
    RRef,
    Queue(Kind),
    Cont,
    Slots,
    Rc(Count, &'static str),
    Boxed(&'static str),
    Gen(&'static str),
    Atomic,
    Mutex,
    Option,
    Fn(Option<Edges>),
    FnRet,
    FnCap,
}

impl Wrap {
    /// W-Type's variance table as core.md clause 7 states it, written independently of
    /// `Position::variance`.
    fn variance(self) -> Variance {
        match self {
            Wrap::Borrow(_) | Wrap::RRef | Wrap::Rc(..) | Wrap::Boxed(_) | Wrap::FnRet => {
                Variance::Co
            }
            Wrap::Queue(_) | Wrap::Cont | Wrap::Slots | Wrap::Fn(_) => Variance::Contra,
            Wrap::Gen(_) | Wrap::Atomic | Wrap::Mutex | Wrap::Option | Wrap::FnCap => Variance::Inv,
        }
    }
}

/// The variance of the position a leaf inside `ws` sits at.
fn composed(ws: &[Wrap]) -> Variance {
    ws.iter().fold(Variance::Co, |v, w| v.then(w.variance()))
}

/// Whether a leaf inside `ws` may be written through one of them (`Ty::writes_through`).
fn written(ws: &[Wrap]) -> bool {
    ws.iter()
        .any(|w| matches!(w, Wrap::Borrow(Mutability::Mut)))
}

/// `Variance::admits` at the leaf's position inside `ws`.
fn leaf_admits(ws: &[Wrap], a: &Ty, b: &Ty) -> bool {
    match composed(ws) {
        Variance::Co => a.admits_at(b, written(ws)),
        Variance::Contra => b.admits_at(a, written(ws)),
        Variance::Inv => a.equiv(b),
    }
}

fn fn_ty(caps: Vec<CapParam>, ps: Vec<Ty>, ret: Ty, env: Option<Edges>) -> Ty {
    Ty::Fn(Box::new(FnTy {
        rparams: Vec::new(),
        caps,
        params: ps,
        ret,
        limit: env.map(BoundExpr::edges),
        portable: false,
    }))
}

fn wrap(ws: &[Wrap], leaf: Ty) -> Ty {
    ws.iter().rev().fold(leaf, |t, w| match *w {
        Wrap::Borrow(m) => Ty::Borrow(m, Box::new(t), None),
        Wrap::RRef => Ty::RRef("r".to_string(), Box::new(t)),
        Wrap::Queue(k) => Ty::Queue(Box::new(t), k),
        Wrap::Cont => Ty::Cont(Box::new(t), Kind::Once),
        Wrap::Slots => Ty::Slots(Box::new(t), Kind::Once),
        Wrap::Rc(c, r) => Ty::Rc(c, r.to_string(), Box::new(t)),
        Wrap::Boxed(r) => Ty::Boxed(r.to_string(), Box::new(t)),
        Wrap::Gen(r) => Ty::Gen(r.to_string(), Box::new(t)),
        Wrap::Atomic => Ty::Atomic(Box::new(t)),
        Wrap::Mutex => Ty::Mutex(Box::new(t)),
        Wrap::Option => Ty::Named("Option".into(), None, vec![t]),
        Wrap::Fn(env) => fn_ty(Vec::new(), vec![t], Ty::Unit, env),
        Wrap::FnRet => fn_ty(Vec::new(), vec![Ty::Int], t, None),
        Wrap::FnCap => fn_ty(
            vec![CapParam {
                name: "c".to_string(),
                effect: "Cell".to_string(),
                region: None,
                bound: BoundDecl::default(),
                span: Span::default(),
                binder: None,
                effect_args: vec![(t, Span::default())],
                reserve: false,
            }],
            Vec::new(),
            Ty::Unit,
            None,
        ),
    })
}

#[hegel::composite]
fn wraps(tc: &TestCase) -> Vec<Wrap> {
    let envs = vec![None, Some(Edges::default()), Some(ONLY_A), Some(ONLY_S)];
    let kinds = vec![Kind::Linear, Kind::Once];
    let n = tc.draw(gs::integers::<usize>().max_value(2));
    (0..n)
        .map(|_| match tc.draw(gs::integers::<u8>().max_value(13)) {
            0 => Wrap::Borrow(Mutability::of(tc.draw(gs::booleans()))),
            1 => Wrap::Queue(tc.draw(gs::sampled_from(kinds.clone()))),
            2 => Wrap::Rc(
                tc.draw(gs::sampled_from(vec![Count::Plain, Count::Atomic])),
                tc.draw(gs::sampled_from(vec!["r", "s"])),
            ),
            3 => Wrap::Boxed(tc.draw(gs::sampled_from(vec!["r", "s"]))),
            4 => Wrap::Gen(tc.draw(gs::sampled_from(vec!["r", "s"]))),
            5 => Wrap::Option,
            6 => Wrap::Fn(tc.draw(gs::sampled_from(envs.clone()))),
            7 => Wrap::RRef,
            8 => Wrap::Cont,
            9 => Wrap::Slots,
            10 => Wrap::Atomic,
            11 => Wrap::Mutex,
            12 => Wrap::FnRet,
            _ => Wrap::FnCap,
        })
        .collect()
}

/// A type without constructors around it; a release-list owner with probability `owner`.
#[hegel::composite]
fn leaf(tc: &TestCase, owner: f64) -> Ty {
    if tc.draw(gs::weighted_booleans(owner)) {
        let ts: Vec<&str> = tc.draw(
            gs::vecs(gs::sampled_from(vec!["A", "B", "C"]))
                .unique(true)
                .max_size(3),
        );
        let cls = tc.draw(gs::sampled_from(vec![
            RegionClass::Tracked,
            RegionClass::Pool,
        ]));
        let brand: Option<&str> = tc.draw(gs::sampled_from(vec![None, Some("p"), Some("q")]));
        return Ty::Owner(
            cls,
            brand.map(str::to_string),
            ts.into_iter().map(named).collect(),
        );
    }
    match tc.draw(gs::integers::<u8>().max_value(7)) {
        0 => Ty::Unit,
        1 => Ty::Int,
        2 => Ty::Never,
        3 => Ty::Error,
        4 => Ty::NewQueue,
        5 => named(tc.draw(gs::sampled_from(vec!["A", "B"]))),
        6 => {
            let brand: Option<&str> = tc.draw(gs::sampled_from(vec![None, Some("p")]));
            Ty::Owner(RegionClass::Arena, brand.map(str::to_string), Vec::new())
        }
        _ => Ty::Bool,
    }
}

/// `n` small types, each built around the same constructors as the others with probability
/// one half (independent types rarely join).
#[hegel::composite]
fn tys(tc: &TestCase, n: usize) -> Vec<Ty> {
    let shared = tc.draw(wraps());
    (0..n)
        .map(|_| {
            let ws = if tc.draw(gs::booleans()) {
                shared.clone()
            } else {
                tc.draw(wraps())
            };
            wrap(&ws, tc.draw(leaf(0.3)))
        })
        .collect()
}

#[hegel::test(test_cases = 1000)]
fn join_ty_commutes(tc: TestCase) {
    let ts = tc.draw(tys(2));
    let (a, b) = (&ts[0], &ts[1]);
    match (join_ty(a, b), join_ty(b, a)) {
        (Some(x), Some(y)) => assert!(equiv(&x, &y), "{a} ⊔ {b}: {x} vs {y}"),
        (None, None) => {}
        (x, y) => panic!("{a} ⊔ {b} = {x:?}, {b} ⊔ {a} = {y:?}"),
    }
}

/// Whether every release list in `t`, at any depth, holds each type once.
fn lists_are_sets(t: &Ty) -> bool {
    match t {
        Ty::Owner(_, _, ts) => {
            (ts.iter().enumerate()).all(|(i, x)| !ts[..i].contains(x) && lists_are_sets(x))
        }
        _ => t.args().all(|(_, a)| lists_are_sets(a)),
    }
}

// The join is the type of the `if`: code past it relies on it admitting either branch.
#[hegel::test(test_cases = 1000)]
fn join_ty_admits_both(tc: TestCase) {
    let ts = tc.draw(tys(2));
    let (a, b) = (&ts[0], &ts[1]);
    if let Some(j) = join_ty(a, b) {
        assert!(admits(&j, a) && admits(&j, b), "{a} ⊔ {b} = {j}");
        assert!(lists_are_sets(&j), "{a} ⊔ {b} = {j}");
    }
}

// When one branch admits the other, the join is that branch, in either order (decision 103).
#[hegel::test(test_cases = 1000)]
fn join_ty_is_the_branch_admitting_the_other(tc: TestCase) {
    let ts = tc.draw(tys(2));
    let (a, b) = (&ts[0], &ts[1]);
    if a.same(b) {
        assert_eq!(join_ty(a, b).as_ref(), Some(a), "{a} ⊔ {b}");
        if !b.same(a) {
            assert_eq!(join_ty(b, a).as_ref(), Some(a), "{b} ⊔ {a}");
        }
    }
}

#[hegel::test(test_cases = 1000)]
fn same_is_a_preorder(tc: TestCase) {
    let ts = tc.draw(tys(3));
    let (a, b, c) = (&ts[0], &ts[1], &ts[2]);
    assert!(a.same(a));
    if a.same(b) && b.same(c) {
        assert!(a.same(c), "{a} ≥ {b} ≥ {c}");
    }
}

// `Ty::equiv`, the one-walk comparison invariant positions use, is mutual `same`.
#[hegel::test(test_cases = 1000)]
fn equiv_is_mutual_same(tc: TestCase) {
    let ts = tc.draw(tys(2));
    let (a, b) = (&ts[0], &ts[1]);
    assert_eq!(a.equiv(b), equiv(a, b), "{a} ≡ {b}");
    let ws = tc.draw(wraps());
    let (wa, wb) = (wrap(&ws, a.clone()), wrap(&ws, b.clone()));
    assert_eq!(wa.equiv(&wb), equiv(&wa, &wb), "{wa} ≡ {wb}");
}

#[hegel::test]
fn join_ty_idempotent(tc: TestCase) {
    let a = tc.draw(tys(1)).remove(0);
    assert_eq!(join_ty(&a, &a), Some(a));
}

#[hegel::test]
fn join_ty_never_is_identity_and_error_absorbs(tc: TestCase) {
    let a = tc.draw(tys(1)).remove(0);
    assert_eq!(join_ty(&Ty::Never, &a), Some(a.clone()));
    assert_eq!(join_ty(&a, &Ty::Never), Some(a.clone()));
    assert_eq!(join_ty(&Ty::Error, &a), Some(Ty::Error));
    assert_eq!(join_ty(&a, &Ty::Error), Some(Ty::Error));
}

// `Error` absorbs where an undefined join would have been reported, so only joins defined
// both ways are compared.
#[hegel::test(test_cases = 500)]
fn join_ty_associative_where_defined(tc: TestCase) {
    let ts = tc.draw(tys(3));
    let (a, b, c) = (&ts[0], &ts[1], &ts[2]);
    let left = join_ty(a, b).and_then(|ab| join_ty(&ab, c));
    let right = join_ty(b, c).and_then(|bc| join_ty(a, &bc));
    if let (Some(l), Some(r)) = (&left, &right) {
        assert!(
            equiv(l, r),
            "({a} ⊔ {b}) ⊔ {c} = {l}, {a} ⊔ ({b} ⊔ {c}) = {r}"
        );
    }
}

// W-Type's table is `Position::variance`: each constructor's argument sits at the position whose
// variance core.md states, and `with_args` rebuilds what `args` takes apart.
#[test]
fn args_follow_core_md_table() {
    let all = [
        Wrap::Borrow(Mutability::Shared),
        Wrap::Borrow(Mutability::Mut),
        Wrap::RRef,
        Wrap::Queue(Kind::Once),
        Wrap::Cont,
        Wrap::Slots,
        Wrap::Rc(Count::Plain, "r"),
        Wrap::Rc(Count::Atomic, "r"),
        Wrap::Boxed("r"),
        Wrap::Gen("r"),
        Wrap::Atomic,
        Wrap::Mutex,
        Wrap::Option,
        Wrap::Fn(None),
        Wrap::FnRet,
        Wrap::FnCap,
    ];
    for w in all {
        let t = wrap(&[w], Ty::Str);
        let at: Vec<Position> = (t.args())
            .filter(|(_, a)| **a == Ty::Str)
            .map(|(p, _)| p)
            .collect();
        assert!(
            matches!(at[..], [p] if p.variance() == w.variance()),
            "{t}: {at:?}"
        );
        assert_eq!(t.with_args(t.args().map(|(_, a)| a.clone())), t);
    }
}

// `same` lifts the base order (release lists) through constructors by the composed variance of
// the position, and nothing else.
#[hegel::test(test_cases = 1000)]
fn same_follows_variance_table(tc: TestCase) {
    let ws = tc.draw(wraps());
    let (a, b) = (tc.draw(leaf(0.8)), tc.draw(leaf(0.8)));
    let (wa, wb) = (wrap(&ws, a.clone()), wrap(&ws, b.clone()));
    assert_eq!(wa.same(&wb), leaf_admits(&ws, &a, &b), "{wa} ≥ {wb}");
}

// The join below constructors is the leaves' bound at the composed variance: a join where
// covariant, a meet where contravariant, equality where invariant.
#[hegel::test(test_cases = 1000)]
fn bound_follows_variance_table(tc: TestCase) {
    let ws = tc.draw(wraps());
    let (a, b) = (tc.draw(leaf(0.8)), tc.draw(leaf(0.8)));
    let (wa, wb) = (wrap(&ws, a.clone()), wrap(&ws, b.clone()));
    let want = bound(composed(&ws), &a, &b, written(&ws)).map(|l| wrap(&ws, l));
    match (bound_ty(&wa, &wb), want) {
        (Some(x), Some(y)) => assert!(equiv(&x, &y), "{wa} ⊔ {wb} = {x}, not {y}"),
        (None, None) => {}
        (x, y) => panic!("{wa} ⊔ {wb} = {x:?}, table says {y:?}"),
    }
}

// A meet is below both: what is consumed as it, either branch consumes.
#[hegel::test(test_cases = 1000)]
fn meet_is_below_both(tc: TestCase) {
    let ws = tc.draw(wraps());
    let a = wrap(&ws, tc.draw(leaf(0.8)));
    let b = wrap(&ws, tc.draw(leaf(0.8)));
    if let Some(m) = bound(Variance::Contra, &a, &b, false) {
        assert!(a.same(&m) && b.same(&m), "{a} ⊓ {b} = {m}");
        assert!(lists_are_sets(&m), "{a} ⊓ {b} = {m}");
    }
}

// ---------------------------------------------------------------------------------------------
// `Eff::join`, `Eff::join_here`

/// One expression's effect, its sites marked at one line or (like `join_here`'s) not at all.
#[hegel::composite]
fn eff_piece(tc: &TestCase) -> Eff {
    let lv = || gs::sampled_from(levels());
    let atoms: Vec<(Atom, Level)> = (["Db", "Fs", "Throw"].iter())
        .map(|n| Atom::named(*n))
        .chain([
            Atom::any(),
            Atom::terminates(),
            Atom::Ground(GroundAtom::Block),
        ])
        .flat_map(|a| levels().into_iter().map(move |l| (a.clone(), l)))
        .collect();
    let uid = || gs::integers::<usize>().max_value(3);
    let cb = || gs::sampled_from(vec!["f".to_string(), "g".to_string()]);
    let uids = || tc.draw(gs::vecs(uid()).max_size(2));
    let uid_set = || {
        tc.draw(gs::btree_sets(uid()).max_size(2))
            .into_iter()
            .collect()
    };
    let flags = || tc.draw(gs::vecs(gs::booleans()).max_size(2));
    let mut e = Eff {
        aborts: tc
            .draw(gs::btree_sets(lv()).max_size(2))
            .into_iter()
            .collect(),
        raises: VecSet::new(),
        susp: tc
            .draw(gs::btree_sets(lv()).max_size(2))
            .into_iter()
            .collect(),
        strict: tc.draw(gs::booleans()),
        resumes: uid_set(),
        atoms: (tc
            .draw(gs::btree_sets(gs::sampled_from(atoms)).max_size(3))
            .into_iter())
        .collect(),
        gets: tc.draw(gs::btree_sets(gs::sampled_from(vec![
            "r".to_string(),
            HOME.to_string(),
        ]))),
        caps: uid_set(),
        diverge: tc.draw(gs::booleans()),
        calls: tc.draw(gs::btree_sets(cb())).into_iter().collect(),
        reenter: (tc.draw(gs::vecs(cb()).max_size(2)).into_iter())
            .zip(uids())
            .collect(),
        enters: uid_set(),
        backs: uid_set(),
        susp_on: uid_set(),
        cleanup_on: uid_set(),
        cleanup_handed: (tc.draw(gs::vecs(cb()).max_size(2)).into_iter())
            .zip(uids())
            .map(|(g, u)| (g, 0, u))
            .collect(),
        cleanup_calls: tc.draw(gs::btree_sets(cb())).into_iter().collect(),
        reenter_caps: uids().into_iter().zip(uids()).collect(),
        takes: (uids().into_iter())
            .map(|cap| Take {
                cap,
                op: "o".to_string(),
                susp: cap % 2 == 0,
            })
            .collect(),
        kept: (uids().into_iter().zip(uids()))
            .map(|(x, u)| (Taker::Cap(x, "o".to_string()), u, "o".to_string()))
            .collect(),
        sched: tc.draw(gs::booleans()),
        held: uid_set(),
        loans: Loans {
            caps: (uids().into_iter().zip(uids()).zip(flags()))
                .map(|((a, b), x)| (a, b, x))
                .collect(),
            over: (uids().into_iter().zip(uids()).zip(flags()))
                .map(|((a, b), x)| (a, b, x))
                .collect(),
            calls: (uids().into_iter())
                .zip(tc.draw(gs::vecs(cb()).max_size(2)))
                .zip(flags())
                .map(|((a, g), x)| (a, LoanSite::Callback(g), x))
                .collect(),
        },
        sites: Sites::default(),
        why: EffWhy::default(),
    };
    // Causes for some of the facts that hold; the rest hold unannotated (`Fixed`).
    let cause = || {
        gs::sampled_from(vec![
            Cause::Fixed,
            Cause::Cap(1, Narrowing::Attr(BoundAttr::Any)),
            Cause::Cap(2, Narrowing::Attr(BoundAttr::Shared)),
            Cause::Iface(IfaceStep::AnswerCopy),
        ])
    };
    let fact = || -> Fact {
        tc.draw(gs::btree_sets(cause()).max_size(2))
            .into_iter()
            .collect()
    };
    for l in e.aborts.clone() {
        e.abort(l, fact(), tc.draw(gs::booleans()));
    }
    for l in e.susp.clone() {
        e.suspend(l, fact());
    }
    for u in e.held.clone() {
        e.hold(u, fact());
    }
    for u in e.resumes.clone() {
        e.resume_on(u, fact());
    }
    if e.strict {
        e.migrate(fact());
    }
    if e.sched {
        e.schedule(fact());
    }
    if e.diverge {
        e.may_diverge(fact());
    }
    if let Some(line) = tc.draw(gs::optional(
        gs::integers::<u32>().min_value(1).max_value(9),
    )) {
        e.mark_sites(at(line), ExprId::default());
    }
    e
}

/// The effect of a sequence of expressions, as the checker builds it.
#[hegel::composite]
fn eff(tc: &TestCase) -> Eff {
    let mut e = Eff::default();
    for p in tc.draw(gs::vecs(eff_piece()).max_size(3)) {
        e.join(p);
    }
    e
}

/// What has a site, not where: which atom names, edge targets and edge kinds can be located.
#[derive(Debug, PartialEq, Eq)]
struct Sited {
    names: BTreeSet<Atom>,
    levels: BTreeSet<Level>,
    edges: [bool; 2],
    diverge: bool,
}

/// An `Eff`'s `cleanup_on`, `cleanup_handed` and `cleanup_calls`.
type Cleanup = (
    VecSet<usize>,
    VecSet<(String, usize, usize)>,
    VecSet<String>,
);

/// The order-independent part of an `Eff`: everything but where each part first arose.
#[derive(Debug, PartialEq, Eq)]
struct EffKey {
    aborts: VecSet<Level>,
    raises: Vec<Level>,
    susp: VecSet<Level>,
    flags: [bool; 3],
    atoms: VecSet<(Atom, Level)>,
    gets: BTreeSet<String>,
    caps: VecSet<usize>,
    calls: VecSet<String>,
    reenter: VecSet<(String, usize)>,
    cleanup: Cleanup,
    enters: VecSet<usize>,
    reenter_caps: VecSet<(usize, usize)>,
    takes: VecSet<Take>,
    kept: VecSet<Kept>,
    held: VecSet<usize>,
    resumes: VecSet<usize>,
    loans: Loans,
    sited: Sited,
    why: Vec<(String, Fact)>,
}

fn eff_key(e: &Eff) -> EffKey {
    EffKey {
        aborts: e.aborts.clone(),
        raises: (e.aborts.iter())
            .filter(|l| e.raises.contains(l))
            .copied()
            .collect(),
        susp: e.susp.clone(),
        flags: [e.strict, e.diverge, e.sched],
        atoms: e.atoms.clone(),
        gets: e.gets.clone(),
        caps: e.caps.clone(),
        calls: e.calls.clone(),
        reenter: e.reenter.clone(),
        cleanup: (
            e.cleanup_on.clone(),
            e.cleanup_handed.clone(),
            e.cleanup_calls.clone(),
        ),
        enters: e.enters.clone(),
        reenter_caps: e.reenter_caps.clone(),
        takes: e.takes.clone(),
        kept: e.kept.clone(),
        held: e.held.clone(),
        resumes: e.resumes.clone(),
        loans: e.loans.clone(),
        sited: Sited {
            names: (e.names().into_iter())
                .filter(|n| e.site_of(n).is_some())
                .collect(),
            levels: (e.aborts.iter().chain(&e.susp))
                .filter(|&&l| e.level_site(l).is_some())
                .copied()
                .collect(),
            edges: [ONLY_A, ONLY_S].map(|k| e.edge_site(k).is_some()),
            diverge: e.diverge_site().is_some(),
        },
        why: (e.aborts.iter())
            .map(|l| (format!("A{l}"), e.aborts_why(|x| x == *l)))
            .chain((e.susp.iter()).map(|l| (format!("S{l}"), e.susp_why(|x| x == *l))))
            .chain(e.held.iter().map(|u| (format!("H{u}"), e.held_why(*u))))
            .chain((e.resumes.iter()).map(|u| (format!("R{u}"), e.resumes_why(*u))))
            .chain([
                ("M".to_string(), e.strict_why()),
                ("Q".to_string(), e.sched_why()),
                ("V".to_string(), e.diverge_why()),
            ])
            .collect(),
    }
}

/// `Sites` keeps its maps private; its `Debug` is the only full view of where parts arose.
fn sites_of(e: &Eff) -> String {
    format!("{:?}", e.sites)
}

fn joined(a: &Eff, b: &Eff) -> Eff {
    let mut out = a.clone();
    out.join(b.clone());
    out
}

fn eff_le(a: &Eff, b: &Eff) -> bool {
    let (ka, kb) = (eff_key(a), eff_key(b));
    let flags = ka.flags.iter().zip(kb.flags).all(|(&x, y)| !x || y);
    ka.aborts.is_subset(&kb.aborts)
        && ka.raises.iter().all(|l| kb.raises.contains(l))
        && ka.susp.is_subset(&kb.susp)
        && flags
        && ka.atoms.is_subset(&kb.atoms)
        && ka.gets.is_subset(&kb.gets)
        && ka.caps.is_subset(&kb.caps)
        && ka.calls.is_subset(&kb.calls)
        && ka.reenter.is_subset(&kb.reenter)
        && ka.cleanup.0.is_subset(&kb.cleanup.0)
        && ka.cleanup.1.is_subset(&kb.cleanup.1)
        && ka.cleanup.2.is_subset(&kb.cleanup.2)
        && ka.enters.is_subset(&kb.enters)
        && ka.reenter_caps.is_subset(&kb.reenter_caps)
        && ka.takes.is_subset(&kb.takes)
        && ka.kept.is_subset(&kb.kept)
        && ka.held.is_subset(&kb.held)
        && ka.loans.caps.is_subset(&kb.loans.caps)
        && ka.loans.over.is_subset(&kb.loans.over)
        && ka.loans.calls.is_subset(&kb.loans.calls)
        && ka.sited.names.is_subset(&kb.sited.names)
        && ka.sited.levels.is_subset(&kb.sited.levels)
}

// Which site a part keeps is deliberately the first in evaluation order (left-biased), so
// commutativity covers the parts and which of them have a site, not the site itself.
#[hegel::test]
fn eff_join_commutes(tc: TestCase) {
    let (a, b) = (tc.draw(eff()), tc.draw(eff()));
    assert_eq!(eff_key(&joined(&a, &b)), eff_key(&joined(&b, &a)));
}

// First-arising sites compose, so associativity holds including where each part arose.
#[hegel::test]
fn eff_join_associative(tc: TestCase) {
    let (a, b, c) = (tc.draw(eff()), tc.draw(eff()), tc.draw(eff()));
    let left = joined(&joined(&a, &b), &c);
    let right = joined(&a, &joined(&b, &c));
    assert_eq!(eff_key(&left), eff_key(&right));
    assert_eq!(sites_of(&left), sites_of(&right));
}

#[hegel::test]
fn eff_join_idempotent(tc: TestCase) {
    let a = tc.draw(eff());
    let aa = joined(&a, &a);
    assert_eq!(eff_key(&aa), eff_key(&a));
    assert_eq!(sites_of(&aa), sites_of(&a));
}

#[hegel::test]
fn eff_join_is_monotone_upper_bound(tc: TestCase) {
    let (a, b, c) = (tc.draw(eff()), tc.draw(eff()), tc.draw(eff()));
    let ab = joined(&a, &b);
    assert!(eff_le(&a, &ab) && eff_le(&b, &ab));
    let bigger = joined(&a, &c);
    assert!(eff_le(&ab, &joined(&bigger, &b)));
}

// `join_here` attributes the other effect's parts to the current expression: its parts
// join as `join`'s do, and no site comes over from the other effect.
#[hegel::test]
fn eff_join_here_joins_parts_and_keeps_own_sites(tc: TestCase) {
    let (a, b) = (tc.draw(eff()), tc.draw(eff()));
    let mut here = a.clone();
    here.join_here(b.clone());
    let k = eff_key(&here);
    let j = eff_key(&joined(&a, &b));
    assert_eq!(
        (k.aborts, k.raises, k.susp, k.flags, k.atoms, k.gets, k.caps),
        (j.aborts, j.raises, j.susp, j.flags, j.atoms, j.gets, j.caps)
    );
    assert_eq!(
        (k.calls, k.reenter, k.cleanup, k.enters, k.reenter_caps),
        (j.calls, j.reenter, j.cleanup, j.enters, j.reenter_caps)
    );
    assert_eq!((k.takes, k.kept), (j.takes, j.kept));
    assert_eq!((k.held, k.loans), (j.held, j.loans));
    assert_eq!(sites_of(&here), sites_of(&a));
}

// ---------------------------------------------------------------------------------------------
// `DropRow::join`

const DROP_SRC: &str = "struct A: destruct { x: Int } drop { event(\"a\") }
struct B: destruct { x: Int } drop { event(\"b\") }
struct C: destruct { x: Int } drop { event(\"c\") }
fn main() -> Unit { () }
";

#[derive(Clone, Debug)]
struct DropSpec {
    atoms: BTreeSet<String>,
    gets: BTreeSet<String>,
    puts: BTreeSet<String>,
    frees: BTreeSet<String>,
    /// Indices into `glue_decls`, outermost first.
    glue: Vec<usize>,
}

#[hegel::composite]
fn drop_spec(tc: &TestCase) -> DropSpec {
    let names = || gs::sampled_from(vec!["Db".to_string(), "Fs".to_string()]);
    let regions = || gs::sampled_from(vec!["r".to_string(), "s".to_string(), HOME.to_string()]);
    DropSpec {
        atoms: tc.draw(gs::btree_sets(names())),
        gets: tc.draw(gs::btree_sets(regions())),
        puts: tc.draw(gs::btree_sets(regions())),
        frees: tc.draw(gs::btree_sets(regions())),
        glue: tc.draw(gs::vecs(gs::integers::<usize>().max_value(2)).unique(true)),
    }
}

fn glue_decls(prog: &Program) -> Vec<&StructDecl> {
    ["A", "B", "C"]
        .map(|n| prog.structs.iter().find(|s| s.name == n).expect("declared"))
        .to_vec()
}

fn drop_row<'p>(decls: &[&'p StructDecl], s: &DropSpec) -> DropRow<'p> {
    DropRow {
        atoms: s.atoms.iter().map(|a| EffAtom::named(a.as_str())).collect(),
        gets: s.gets.clone(),
        puts: s.puts.iter().map(|r| Storage::Region(r.clone())).collect(),
        frees: s.frees.clone(),
        glue: (s.glue.iter())
            .map(|&i| super::droprow::Glue {
                s: decls[i],
                home: None,
                args: Vec::new(),
            })
            .collect(),
        params: BTreeSet::new(),
        unseen: false,
    }
}

/// The order-independent part of a drop row: glue runs outermost first, so its order is the
/// order rows were joined in and only its members are compared.
fn drop_key(r: &DropRow<'_>) -> [BTreeSet<String>; 5] {
    let glue = glue_names(r).into_iter().collect();
    [
        r.atoms.iter().map(EffAtom::to_string).collect(),
        r.gets.clone(),
        r.puts.iter().map(Storage::to_string).collect(),
        r.frees.clone(),
        glue,
    ]
}

fn drop_joined<'p>(a: &DropRow<'p>, b: &DropRow<'p>) -> DropRow<'p> {
    let mut out = a.clone();
    out.join(b.clone());
    out
}

fn glue_names(r: &DropRow<'_>) -> Vec<String> {
    r.glue.iter().map(|g| g.s.name.clone()).collect()
}

#[hegel::test]
fn drop_row_join_laws(tc: TestCase) {
    let prog = crate::Analysis::new("drop.w", DROP_SRC)
        .into_program()
        .expect("parses");
    let decls = glue_decls(&prog);
    let [a, b, c] = [(); 3].map(|_| drop_row(&decls, &tc.draw(drop_spec())));
    let ab = drop_joined(&a, &b);
    assert_eq!(drop_key(&ab), drop_key(&drop_joined(&b, &a)));
    let left = drop_joined(&ab, &c);
    let right = drop_joined(&a, &drop_joined(&b, &c));
    assert_eq!(drop_key(&left), drop_key(&right));
    assert_eq!(glue_names(&left), glue_names(&right));
    assert_eq!(glue_names(&drop_joined(&a, &a)), glue_names(&a));
    assert_eq!(drop_key(&drop_joined(&a, &a)), drop_key(&a));
    // Each struct's glue runs once, and what was outermost stays outermost.
    let names = glue_names(&ab);
    assert_eq!(names.iter().collect::<BTreeSet<_>>().len(), names.len());
    assert!(names.starts_with(&glue_names(&a)));
}

// ---------------------------------------------------------------------------------------------
// `Checker::merge`

const FLOW_SRC: &str = "struct L: linear {}
struct D: destruct { x: Int } drop { event(\"d\") }
fn main() -> Unit { () }
";

/// Local slots a flow mentions; the first `LOCAL_TYS.len()` are locals of the context.
const SLOTS: usize = 6;
const LOCAL_TYS: [&str; 4] = ["Int", "L", "D", "Bool"];

/// A function context with one local of each of `LOCAL_TYS`: copy, linear, needing drop.
fn flow_ctx() -> Ctx {
    let mut ctx = Ctx::default();
    for (i, t) in LOCAL_TYS.iter().enumerate() {
        let ty = match *t {
            "Int" => Ty::Int,
            "Bool" => Ty::Bool,
            n => named(n),
        };
        let name = format!("x{i}");
        let l = LocalInfo::new(
            &name,
            LocalKind::Var(None),
            ty,
            Level::default(),
            at(1 + i as u32),
        );
        ctx.locals.push(l);
        ctx.scopes.push(vec![(name, Binding::Local(i))].into());
    }
    ctx
}

#[derive(Clone, Debug)]
struct FlowSpec {
    owned: Vec<bool>,
    origins: Vec<BTreeSet<usize>>,
    dead: bool,
    stores: Vec<(usize, usize, u32)>,
    aborted: Vec<(usize, FlowSpec)>,
}

#[hegel::composite]
fn flow_spec(tc: &TestCase, depth: u32) -> FlowSpec {
    let slot = || gs::integers::<usize>().max_value(SLOTS - 1);
    let n_stores = tc.draw(gs::integers::<usize>().max_value(3));
    let stores = (0..n_stores)
        .map(|_| {
            let line = tc.draw(gs::integers::<u32>().min_value(1).max_value(9));
            (tc.draw(slot()), tc.draw(slot()), line)
        })
        .collect();
    let targets: Vec<usize> = if depth == 0 {
        Vec::new()
    } else {
        tc.draw(
            gs::vecs(gs::integers::<usize>().max_value(2))
                .unique(true)
                .max_size(2),
        )
    };
    FlowSpec {
        owned: tc.draw(gs::vecs(gs::booleans()).max_size(SLOTS)),
        origins: tc.draw(gs::vecs(gs::btree_sets(slot()).max_size(2)).max_size(SLOTS)),
        dead: tc.draw(gs::weighted_booleans(0.2)),
        stores,
        aborted: (targets.into_iter())
            .map(|t| (t, tc.draw(flow_spec(depth - 1))))
            .collect(),
    }
}

fn flow(s: &FlowSpec) -> Flow {
    let mut f = Flow {
        owned: s.owned.clone(),
        dead: s.dead,
        ..Flow::default()
    };
    for (id, o) in s.origins.iter().enumerate() {
        f.set_origins(&[], id, o.clone());
    }
    for &(h, o, line) in &s.stores {
        f.stores.entry((h, o)).or_insert(at(line));
    }
    for (t, sub) in &s.aborted {
        f.aborted.insert(levels()[*t], flow(sub));
    }
    f
}

/// What later code sees of a path: nothing but its abort paths once it is dead.
#[derive(Debug, PartialEq, Eq)]
struct FlowKey {
    live: Option<LiveKey>,
    aborted: BTreeMap<Level, FlowKey>,
}

/// A live path: ownership (on every path, on some) and origins per local (absent = not owned,
/// no origins) and the store pairs, with where each pair arose when compared with sites.
#[derive(Debug, PartialEq, Eq)]
struct LiveKey {
    owned: Vec<(bool, bool)>,
    origins: Vec<BTreeSet<usize>>,
    stores: BTreeMap<(usize, usize), Option<Span>>,
}

fn flow_key(f: &Flow, sites: bool) -> FlowKey {
    let live = (!f.dead).then(|| LiveKey {
        owned: (0..SLOTS).map(|id| (f.get(id), f.may_own(id))).collect(),
        origins: (0..SLOTS).map(|id| f.origins(id).clone()).collect(),
        stores: (f.stores.iter())
            .map(|(&k, &s)| (k, sites.then_some(s)))
            .collect(),
    });
    let aborted = (f.aborted.iter())
        .map(|(&t, a)| (t, flow_key(a, sites)))
        .collect();
    FlowKey { live, aborted }
}

type DiagSet = BTreeSet<(Rule, Span, String)>;

/// Merges `flows` left to right as `right_nested` says, on a fresh checker: the merged path
/// and what the merge reported.
fn merge_all(prog: &Program, flows: [&FlowSpec; 3], right_nested: bool) -> (Flow, DiagSet) {
    let mut c = Checker::new(Index::new(prog), None, None);
    let mut ctx = flow_ctx();
    let [a, b, d] = flows.map(flow);
    let span = at(42);
    let out = if right_nested {
        let bd = c.merge(&mut ctx, b, d, span);
        c.merge(&mut ctx, a, bd, span)
    } else {
        let ab = c.merge(&mut ctx, a, b, span);
        c.merge(&mut ctx, ab, d, span)
    };
    (out, diag_set(&c))
}

fn merge2(prog: &Program, a: &FlowSpec, b: &FlowSpec) -> (Flow, DiagSet) {
    let mut c = Checker::new(Index::new(prog), None, None);
    let out = c.merge(&mut flow_ctx(), flow(a), flow(b), at(42));
    (out, diag_set(&c))
}

fn diag_set(c: &Checker<'_>) -> DiagSet {
    (c.diags.iter())
        .map(|d| (d.rule, d.span, d.msg.clone()))
        .collect()
}

// Which store site a pair keeps is the first predecessor's (R-Escape's primary location), so
// commutativity covers the pairs, not their sites.
#[hegel::test]
fn merge_commutes(tc: TestCase) {
    let prog = crate::Analysis::new("flow.w", FLOW_SRC)
        .into_program()
        .expect("parses");
    let (a, b) = (tc.draw(flow_spec(1)), tc.draw(flow_spec(1)));
    let (ab, dab) = merge2(&prog, &a, &b);
    let (ba, dba) = merge2(&prog, &b, &a);
    assert_eq!(flow_key(&ab, false), flow_key(&ba, false));
    assert_eq!(dab, dba);
}

#[hegel::test]
fn merge_associative(tc: TestCase) {
    let prog = crate::Analysis::new("flow.w", FLOW_SRC)
        .into_program()
        .expect("parses");
    let [a, b, c] = [(); 3].map(|_| tc.draw(flow_spec(1)));
    let (left, dl) = merge_all(&prog, [&a, &b, &c], false);
    let (right, dr) = merge_all(&prog, [&a, &b, &c], true);
    assert_eq!(flow_key(&left, true), flow_key(&right, true));
    assert_eq!(dl, dr);
}

#[hegel::test]
fn merge_idempotent(tc: TestCase) {
    let prog = crate::Analysis::new("flow.w", FLOW_SRC)
        .into_program()
        .expect("parses");
    let a = tc.draw(flow_spec(1));
    let (aa, diags) = merge2(&prog, &a, &a);
    assert_eq!(flow_key(&aa, true), flow_key(&flow(&a), true));
    assert!(diags.is_empty(), "{diags:?}");
}

// Past a join a value is owned only if every live path owns it (a deferred pseudo-local, which
// these `Var`s are not, if any does) and maybe owned if any does, and a borrow may hold what
// any live path stored; disagreement on an owed value is reported exactly when there is one.
#[hegel::test]
fn merge_bounds_live_paths(tc: TestCase) {
    let prog = crate::Analysis::new("flow.w", FLOW_SRC)
        .into_program()
        .expect("parses");
    let (a, b) = (tc.draw(flow_spec(0)), tc.draw(flow_spec(0)));
    tc.assume(!a.dead && !b.dead);
    let (out, diags) = merge2(&prog, &a, &b);
    let (fa, fb) = (flow(&a), flow(&b));
    let c = Checker::new(Index::new(&prog), None, None);
    let ctx = flow_ctx();
    for id in 0..SLOTS {
        assert_eq!(out.get(id), fa.get(id) && fb.get(id));
        assert_eq!(out.may_own(id), fa.may_own(id) || fb.may_own(id));
        assert!(out.origins(id).is_superset(fa.origins(id)));
        assert!(out.origins(id).is_superset(fb.origins(id)));
    }
    let disagree = (0..LOCAL_TYS.len())
        .filter(|&id| fa.get(id) != fb.get(id) && c.owes(&ctx.locals[id]))
        .count();
    assert_eq!(diags.len(), disagree);
}

// ---------------------------------------------------------------------------------------------
// A loop's warm start (`HeadState::below` / `HeadState::warm`, decision 564)

/// A loop head over `SLOTS` locals: origins, owners (absent = foreign) and stale tokens by uid,
/// each unconditional or after some of two callbacks, and loans by node with their storage.
#[derive(Clone, Debug)]
struct HeadSpec {
    origins: Vec<BTreeSet<usize>>,
    owners: Vec<Option<Owner>>,
    stale: Vec<(usize, Vec<bool>)>,
    loans: BTreeMap<usize, BTreeSet<usize>>,
}

#[hegel::composite]
fn head_spec(tc: &TestCase) -> HeadSpec {
    let slot = || gs::integers::<usize>().max_value(SLOTS - 1);
    let owner = gs::sampled_from(vec![
        None,
        Some(Owner::Fresh),
        Some(Owner::OwnCont),
        Some(Owner::Own),
    ]);
    let n_stale = tc.draw(gs::integers::<usize>().max_value(2));
    HeadSpec {
        origins: tc.draw(gs::vecs(gs::btree_sets(slot()).max_size(2)).max_size(SLOTS)),
        owners: tc.draw(gs::vecs(owner).max_size(SLOTS)),
        stale: (0..n_stale)
            .map(|_| {
                let uid = tc.draw(gs::integers::<usize>().max_value(2));
                (
                    uid,
                    tc.draw(gs::vecs(gs::booleans()).min_size(2).max_size(2)),
                )
            })
            .collect(),
        loans: tc.draw(gs::btree_maps(slot(), gs::btree_sets(slot()).max_size(2)).max_size(2)),
    }
}

fn head_flow(s: &HeadSpec) -> (Ctx, Flow) {
    let mut f = Flow::default();
    for (id, o) in s.origins.iter().enumerate() {
        f.set_origins(&[], id, o.clone());
    }
    for (id, o) in s.owners.iter().enumerate() {
        if let Some(o) = o {
            f.set_owner(id, *o);
        }
    }
    for (uid, calls) in &s.stale {
        let calls = (["a", "b"].iter().zip(calls))
            .filter(|(_, c)| **c)
            .map(|(n, _)| n.to_string())
            .collect();
        let s = Stale {
            at: at(1),
            doing: String::new(),
            name: format!("c{uid}"),
            unportable: "E".into(),
            calls,
            why: (fixed(), fixed()),
        };
        join_stale(&mut f.stale, &BTreeMap::from([(*uid, s)]));
    }
    let loan = |base: &BTreeSet<usize>| loanstate::Loan {
        excl: true,
        base: base.clone(),
        behind: BTreeSet::new(),
        path: Vec::new(),
        via: BTreeSet::new(),
        what: "&mut x".into(),
        span: at(1),
        lent: None,
        holder: false,
        repoint: None,
        may: BTreeMap::new(),
        below: Vec::new(),
        recv: None,
    };
    let mut ctx = Ctx::default();
    ctx.nodes.loans = (s.loans.iter()).map(|(&l, b)| (l, loan(b))).collect();
    (ctx, f)
}

type HeadKey = (
    Vec<BTreeSet<usize>>,
    BTreeMap<usize, Owner>,
    BTreeMap<usize, Stale>,
    BTreeMap<usize, BTreeSet<usize>>,
);

fn head_key(c: &Ctx, f: &Flow) -> HeadKey {
    let origins = (0..SLOTS).map(|id| f.origins(id).clone()).collect();
    let loans = (c.nodes.loans.iter())
        .map(|(&l, x)| (l, x.base.clone()))
        .collect();
    (origins, f.owners.clone(), f.stale.clone(), loans)
}

// Joining a previous run's head into a loop's head and its loans into the code unit's
// (`warm`, every stale token's capability in scope) changes them exactly when that head is not
// at or below it (`below`), says so, gives an upper bound of both, and is idempotent; `below`
// is reflexive.
#[hegel::test]
fn warm_joins_exactly_what_is_not_below(tc: TestCase) {
    let (sx, sy) = (tc.draw(head_spec()), tc.draw(head_spec()));
    let ((cx, x), (cy, y)) = (head_flow(&sx), head_flow(&sy));
    let caps: BTreeSet<usize> = (0..3).collect();
    let (hx, hy) = (HeadState::of(&cx, &x, SLOTS), HeadState::of(&cy, &y, SLOTS));
    assert!(hx.below(&hx));
    let (mut c, mut h) = head_flow(&sy);
    let changed = hx.warm(&mut c, &mut h, SLOTS, &caps);
    assert_eq!(changed, head_key(&c, &h) != head_key(&cy, &y));
    assert_eq!(hx.below(&hy), !changed);
    let hh = HeadState::of(&c, &h, SLOTS);
    assert!(hx.below(&hh) && hy.below(&hh));
    let again = head_key(&c, &h);
    assert!(!hx.warm(&mut c, &mut h, SLOTS, &caps));
    assert_eq!(head_key(&c, &h), again);
}

// ---------------------------------------------------------------------------------------------
// Type parameter bound lattices (`Destr::join` / `Destr::meet`, kind bounds)

/// A type parameter bound's non-row attributes (`Destr`, `copy`, `portable`, `fix`), ordered by
/// admissibility: `a.admits(&b)` when every type satisfying `b` also satisfies `a` (`b` is at
/// least as restrictive as `a`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct KindBound {
    destr: Destr,
    copy: bool,
    portable: bool,
    fix: bool,
}

impl KindBound {
    /// Join in the admissibility lattice (least upper bound: admits both `self` and `o`).
    fn join(self, o: Self) -> Self {
        Self {
            destr: self.destr.join(o.destr),
            copy: self.copy && o.copy,
            portable: self.portable && o.portable,
            fix: self.fix || o.fix,
        }
    }

    /// Meet in the admissibility lattice (greatest lower bound: requires both `self` and `o`).
    fn meet(self, o: Self) -> Self {
        Self {
            destr: self.destr.meet(o.destr),
            copy: self.copy || o.copy,
            portable: self.portable || o.portable,
            fix: self.fix && o.fix,
        }
    }

    /// Partial order `self <= o` (`o` admits everything `self` admits).
    fn le(self, o: Self) -> bool {
        self.destr <= o.destr
            && (self.copy || !o.copy)
            && (self.portable || !o.portable)
            && (!self.fix || o.fix)
    }
}

#[hegel::composite]
fn kind_bound(tc: &TestCase) -> KindBound {
    let destr = tc.draw(gs::sampled_from(vec![
        Destr::Forget,
        Destr::Destruct,
        Destr::Linear,
    ]));
    KindBound {
        destr,
        copy: tc.draw(gs::booleans()),
        portable: tc.draw(gs::booleans()),
        fix: tc.draw(gs::booleans()),
    }
}

#[hegel::test]
fn kind_bound_lattice_laws(tc: TestCase) {
    let [a, b, c] = [(); 3].map(|_| tc.draw(kind_bound()));
    // Commutativity.
    assert_eq!(a.join(b), b.join(a));
    assert_eq!(a.meet(b), b.meet(a));
    // Associativity.
    assert_eq!(a.join(b).join(c), a.join(b.join(c)));
    assert_eq!(a.meet(b).meet(c), a.meet(b.meet(c)));
    // Idempotence.
    assert_eq!(a.join(a), a);
    assert_eq!(a.meet(a), a);
    // Absorption.
    assert_eq!(a.join(a.meet(b)), a);
    assert_eq!(a.meet(a.join(b)), a);
    // Order consistency: `a <= b` iff `a.join(b) == b` iff `a.meet(b) == a`.
    assert_eq!(a.le(b), a.join(b) == b);
    assert_eq!(a.le(b), a.meet(b) == a);
    assert!(a.le(a.join(b)) && b.le(a.join(b)));
    assert!(a.meet(b).le(a) && a.meet(b).le(b));
}

// ---------------------------------------------------------------------------------------------
// `Facts` against a brute-force model of three locals in -3..=3.

mod fact_model;
