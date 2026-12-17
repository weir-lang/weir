//! Differential checks through the same binary records as the CLI, including caller diagnostics.

use std::collections::{BTreeMap, BTreeSet};

use crate::check::summary::InstSummary;
use crate::check::{
    Certificates, Literals, Persisted, Prior, Read, Report, UnitName, certificate_key,
    report_certified,
};
use crate::syntax::{ItemId, Program};

/// `h`'s bound on `a` is inferred `any` (corpus A-bound-infer-single-before-group): its summary
/// keeps the R-Migrate constraints that narrowed it, which an R-Bound at a call quotes.
const INFERRED: &str = "\
    fn h[b: Io, a: Io, al: Alloc, fr: Free](x: Int) -> Int { let r = rc[al](x); a.readable() on_abort { destroy r }; let v = *r; destroy r; b.readable(); v }\n\
    fn main[al: Alloc, fr: Free]() -> Int { with ws = WorkStealing { with le = LocalExecutor { h[ws, le, al, fr](1) } } }";

/// `run` holds an `Rc` across its call of `g` (A-migrate-callback-held-local): its summary pins
/// that call, at its position, which an R-Migrate at a call quotes.
const PINNED: &str = "\
    fn run[al: Alloc, fr: Free](g: fn() -> Unit) -> Int { let r = rc[al](1); g() on_abort { destroy r }; let v = *r; destroy r; v }\n\
    fn main[al: Alloc, fr: Free]() -> Int { with io = LocalExecutor { run[al, fr](|| -> Unit { io.readable() }) } }";

/// `h` hands `g` to a `once` op (A-once-op-callback-param-passed-on): `d.go` pins it and may
/// schedule.
const HANDED: &str = "\
    effect Go { once op go(f: fn() -> Unit) -> Unit; }\n\
    handler Now for Go { tail go(f: fn() -> Unit) { f() } }\n\
    fn h[d: Go](g: fn() -> Unit) -> Unit { d.go(g) }\n\
    fn main() -> Unit { with d = Now { h[d](|| -> Unit { event(\"ran\") }) } }";

/// `g` may schedule where `c` is not quiet (A-dead-block-result-param-kernel).
const SCHEDULES: &str = "\
    fn g[c: Throw](a: Int) -> &Int { c.throw(\"m\"); &a }\n\
    fn main[t: Throw]() -> Int { let r = g[t](1); *r }";

/// `cb` runs within `realtime`, which excludes `diverge`, by calling `helper`.
const DIVERGES: &str = "\
    fn helper(n: Int) -> Int { n +% 1 }\n\
    fn cb(n: Int) -> Int within realtime { helper(n) }\n\
    fn main() -> Int { cb(2) }";

/// One `const` read, in `f`, and one `unsafe` block, in `view`.
const BODY_FACTS: &str = "\
    const N: Int = 3;\n\
    fn f(x: Int) -> Int { x +% N }\n\
    fn g(x: Int) -> Int { x *% 2 }\n\
    fn view[p: Panic]() -> u8 { let s = b\"abc\"; let v = unsafe { ptr_slice(slice_ptr(s), 2usize) }; byte_at[p](v, 1usize) }\n\
    fn main[p: Panic]() -> Int { view[p](); f(1) +% g(2) }";

/// Lengths spelled with a `const`, in `make`'s declaration and in its body, where no `let` binds
/// one: `encode_facts` writes a type as its text, which spells the length and loses its value, so
/// a check whose `let` binds such a type has no certificate.
const SPELLED: &str = "\
    const N: usize = 4usize;\n\
    fn count<T>(x: &T) -> usize { 1usize }\n\
    fn make(b: &Array[N] u8) -> usize { count<Array[N] u8>(b) }\n\
    fn main() -> usize { let a = array_repeat(0u8, 4usize); make(&a) }";

/// Programs whose certificates hold, in turn: `init`'s writes through fields, named by text
/// (A-init-out-read-after); a set of several values (A-migrate-guard-abort-value-callee-portable);
/// a declared row's ground atoms, not all of them (A-bound-terminates-declared-row); a named type
/// (A-bound-infer-linear-live).
const WIRED: [&str; 4] = [
    "\
    struct S: forget copy { a: Int, b: Int }\n\
    fn init(p: &out S) -> Unit { p.a = 4; p.b = 5; p.a = p.a +% p.b; }\n\
    fn main() -> Int { let s: S = uninit; init(&mut s); s.a +% s.b }",
    "\
    effect E { fallible op fail() -> Unit; }\n\
    handler F for E { fallible fail() { abort(7) } }\n\
    fn go[e: E]() -> Unit { e.fail() on_abort { with io = WorkStealing { io.readable() }; } }\n\
    fn main() -> Int { with e = F { go[e](); 0 } }",
    "\
    handler Quit[s: Stderr, p: Process] for Process { terminal abort() { s.write(\"q\"); p.abort() } }\n\
    fn f[a: Signal, pr: Process row { block, io, halt, Stderr, Process, diverge }]() -> Int { with p = RtFailsafe[a, pr] { p.panic(\"x\") } }\n\
    fn main[a: Signal, s: Stderr, pr: Process]() -> Int { with q = Quit[s, pr] { f[a, q]() } }",
    "\
    effect Park { once op park() -> Unit; }\n\
    handler Lin for Park { linear park() cont k { resume k(()) } }\n\
    struct L: linear {}\n\
    fn h[c: Park](l: L) -> L { c.park(); l }\n\
    fn main() -> Int { with c = Lin { let l = h[c](L {}); discard l }; 1 }",
];

/// A part of a function's summary a certificate carries though interface text does not.
#[derive(Clone, Copy, Debug)]
enum Holds {
    /// The constraints that narrowed an inferred bound (`InstSummary::why`).
    Why,
    /// Each call of a callback where the body holds what may not move, with its position.
    Pins,
    /// Why the body may reach a scheduling point (`InstSummary::sched`).
    Sched,
}

impl Holds {
    fn of(self, s: &InstSummary) -> bool {
        match self {
            Holds::Why => !s.why.is_empty(),
            Holds::Pins => s.callbacks.iter().flatten().any(|c| !c.pinned.is_empty()),
            Holds::Sched => !s.sched.is_empty(),
        }
    }
}

/// A callee's body edit (`edit` written `now`) and what it leaves its caller.
struct CalleeEdit {
    src: &'static str,
    edit: &'static str,
    now: &'static str,
    callee: &'static str,
    caller: &'static str,
    /// The callee's summary is as it was.
    summary: bool,
    /// Every value the caller's checks read is as it was, so they replay; else the edit makes
    /// the caller fail.
    reads: bool,
}

const CALLEE_EDITS: [CalleeEdit; 3] = [
    // `b` now suspends while the `Rc` is live: `h`'s inferred bounds move and `main`, which
    // supplies `WorkStealing` for `b`, fails them.
    CalleeEdit {
        src: INFERRED,
        edit: "a.readable() on_abort { destroy r }; let v = *r; destroy r; b.readable()",
        now: "b.readable() on_abort { destroy r }; let v = *r; destroy r; a.readable()",
        callee: "h",
        caller: "main",
        summary: false,
        reads: false,
    },
    // `helper` may now diverge, which no summary holds and `realtime` excludes from `cb`.
    CalleeEdit {
        src: DIVERGES,
        edit: "n +% 1",
        now: "if n > 0 { n } else { loop {} }",
        callee: "helper",
        caller: "cb",
        summary: true,
        reads: false,
    },
    // Past every position `h`'s constraints name.
    CalleeEdit {
        src: INFERRED,
        edit: "b.readable(); v }",
        now: "b.readable(); v +% 0 }",
        callee: "h",
        caller: "main",
        summary: true,
        reads: true,
    },
];

/// An edit of `BODY_FACTS`: each pair's first text written as its second.
struct BodyEdit {
    writes: &'static [(&'static str, &'static str)],
    /// The functions it checks again, and those it replays.
    again: &'static [&'static str],
    replays: &'static [&'static str],
    /// How many `const` reads and `unsafe` keywords it leaves.
    left: (usize, usize),
}

const BODY_EDITS: [BodyEdit; 2] = [
    // The read moves from `f` to `g`, inside a second `unsafe` block.
    BodyEdit {
        writes: &[("x +% N", "x +% 3"), ("x *% 2", "unsafe { x *% N }")],
        again: &["f", "g"],
        replays: &["view", "main"],
        left: (1, 2),
    },
    // The only read and the only block go.
    BodyEdit {
        writes: &[
            ("x +% N", "x +% 3"),
            (
                "let v = unsafe { ptr_slice(slice_ptr(s), 2usize) }; byte_at[p](v, 1usize)",
                "byte_at[p](s, 1usize)",
            ),
        ],
        again: &["f", "view"],
        replays: &["g"],
        left: (0, 0),
    },
];

pub(super) fn program(src: &str) -> Program {
    crate::Analysis::new("t.w", src)
        .into_program()
        .expect("parses")
}

/// `prog`'s check, cold or replaying `certs`.
pub(super) fn run(prog: &Program, certs: Option<&Certificates>) -> Report {
    run_with_records(prog, certs).0
}

pub(super) fn run_with_records(
    prog: &Program,
    certs: Option<&Certificates>,
) -> (Report, Option<Certificates>) {
    let key = certificate_key(prog);
    let persisted = Persisted {
        key: &key,
        certs,
        embedded: false,
    };
    report_certified(prog, None, &persisted, None).expect("uncancelled")
}

/// `prog`'s cold check and its certificates as a later process reads them, with the bytes the
/// cache writes: every certificate's literals written, and what is read back writing the same.
fn kept(prog: &Program) -> (Report, Certificates, Vec<u8>) {
    let (cold, certs) = run_with_records(prog, None);
    assert!(cold.diags.is_empty(), "rejected: {:?}", cold.diags);
    let certs = certs.expect("accepted");
    let bytes = certs.encode();
    let read = Certificates::decode(&bytes).expect("reads back");
    assert_eq!(
        read.len(),
        certs.len(),
        "a certificate's literals were left out"
    );
    assert!(read.encode() == bytes, "read back, they write otherwise");
    (cold, read, bytes)
}

/// What a report says, exactly: its diagnostics; every literal fact, a type as spelled; each
/// instance's summary as printed (with the constraints and pin positions the rounds' `==`
/// leaves out) and residual row; and what each instance's checks read.
#[derive(Debug, PartialEq)]
struct Said {
    diags: Vec<String>,
    literals: Vec<String>,
    summaries: Vec<(UnitName, String, String)>,
    reads: BTreeMap<UnitName, BTreeSet<Read>>,
}

fn said(r: &Report, prog: &Program) -> Said {
    Said {
        diags: r.diags.iter().map(|d| format!("{d:?}")).collect(),
        literals: literals(&r.literals),
        summaries: (r.summaries.iter())
            .map(|(u, s)| (u.clone(), format!("{s:?}"), format!("{:?}", s.0.residual)))
            .collect(),
        reads: r.reads(prog),
    }
}

/// Each entry of `l`'s tables as text, sorted: `==` equates `Array[N] u8` with `Array[4] u8`
/// while `N` is 4, which print otherwise.
fn literals(l: &Literals) -> Vec<String> {
    let Literals {
        widths,
        f32s,
        dyns,
        exprs,
        lets,
        let_tys,
        elems,
        frames,
        entailed,
    } = l;
    let mut out: Vec<String> = (widths.iter().map(|e| format!("width {e:?}")))
        .chain(f32s.iter().map(|e| format!("f32 {e:?}")))
        .chain(dyns.iter().map(|e| format!("dyn {e:?}")))
        .chain(exprs.iter().map(|e| format!("expr {e:?}")))
        .chain(lets.iter().map(|e| format!("let {e:?}")))
        .chain(let_tys.iter().map(|e| format!("let type {e:?}")))
        .chain(elems.iter().map(|e| format!("elem {e:?}")))
        .chain(frames.iter().map(|e| format!("frame {e:?}")))
        .chain(entailed.iter().map(|e| format!("entailed {e:?}")))
        .collect();
    out.sort_unstable();
    out
}

/// Function `f`'s published summary in `r`.
fn summary<'r>(r: &'r Report, f: &str) -> &'r InstSummary {
    (r.summaries.iter())
        .find(|(u, _)| matches!(u, UnitName::Fn(n) if n == f))
        .map(|(_, s)| &*s.0.summary)
        .unwrap_or_else(|| panic!("`{f}` has no body instance"))
}

/// Whether `r` ran function `f`'s check rather than replaying it.
fn rechecked(r: &Report, f: &str) -> bool {
    r.rechecked.contains(&UnitName::Fn(f.into()))
}

/// Function `f`'s item in `prog`.
fn item(prog: &Program, f: &str) -> ItemId {
    (prog.fns.iter())
        .find(|d| d.name == f)
        .map(|d| d.span.item)
        .unwrap_or_else(|| panic!("no `{f}`"))
}

/// Summaries holding what interface text leaves out replay whole: the replaying run says what
/// the cold one does, value for value, runs no function's check again, and certifies again
/// exactly what it read.
#[test]
fn what_interface_text_leaves_out_replays_exactly() {
    let cases: [(&str, &str, &[Holds]); 4] = [
        (INFERRED, "h", &[Holds::Why, Holds::Sched]),
        (PINNED, "run", &[Holds::Pins]),
        (HANDED, "h", &[Holds::Pins, Holds::Sched]),
        (SCHEDULES, "g", &[Holds::Sched]),
    ];
    for (src, f, holds) in cases {
        let prog = program(src);
        let (cold, certs, bytes) = kept(&prog);
        for h in holds {
            assert!(h.of(summary(&cold, f)), "`{f}` holds no {h:?}");
        }
        let (warm, again) = run_with_records(&prog, Some(&certs));
        assert_eq!(said(&warm, &prog), said(&cold, &prog), "`{f}`");
        let fns: Vec<&UnitName> = (warm.rechecked.iter())
            .filter(|u| matches!(u, UnitName::Fn(_)))
            .collect();
        assert!(fns.is_empty(), "`{f}`: checked again {fns:?}");
        assert_eq!(
            warm.reused + warm.rechecked.len(),
            cold.reused + cold.rechecked.len(),
            "`{f}`: the run's checks"
        );
        assert!(
            again.expect("accepted").encode() == bytes,
            "`{f}`: certified again otherwise"
        );
    }
}

/// Every value a certificate holds reads back as written: the replaying run says what the cold
/// one does and checks no function again.
#[test]
fn each_value_a_certificate_holds_reads_back() {
    for src in WIRED {
        let prog = program(src);
        let (cold, certs, _) = kept(&prog);
        let warm = run(&prog, Some(&certs));
        assert_eq!(said(&warm, &prog), said(&cold, &prog), "{src}");
        assert!(
            !(warm.rechecked.iter()).any(|u| matches!(u, UnitName::Fn(_))),
            "{src}: checked again {:?}",
            warm.rechecked
        );
    }
}

/// A caller edited into a failure whose notes quote a replayed callee (the constraint that
/// narrowed its bound, the call its pin is at) reports it as the cold check does: the callee
/// replays and the caller is checked again over what it published.
#[test]
fn a_caller_failure_quotes_its_replayed_callee() {
    for (src, edit, now, callee) in [
        (INFERRED, "h[ws, le, al, fr]", "h[le, ws, al, fr]", "h"),
        (PINNED, "LocalExecutor", "WorkStealing", "run"),
    ] {
        let old = program(src);
        let (_, certs, _) = kept(&old);
        let new = program(&src.replacen(edit, now, 1));
        assert_eq!(certificate_key(&old), certificate_key(&new), "{now}");
        let cold = run(&new, None);
        let at = item(&new, callee);
        assert!(
            (cold.diags.iter().flat_map(|d| &d.notes)).any(|n| n.span.item == at),
            "{now}: no note in `{callee}`: {:?}",
            cold.diags
        );
        let warm = run(&new, Some(&certs));
        assert_eq!(said(&warm, &new), said(&cold, &new), "{now}");
        assert!(!rechecked(&warm, callee), "{now}: `{callee}` checked again");
        assert!(rechecked(&warm, "main"), "{now}: `main` replayed");
    }
}

/// A callee's body edit replays its caller only where everything the caller read reads the
/// same: a summary that moves, or a divergence that does (which no summary holds), checks the
/// caller again, from the certificates and from a report made of their replays alike.
#[test]
fn a_callee_edit_replays_its_caller_only_over_the_same_reads() {
    for e in CALLEE_EDITS {
        let now = e.now;
        let old = program(e.src);
        let (cold_old, certs, _) = kept(&old);
        let replayed = run(&old, Some(&certs));
        let new = program(&e.src.replacen(e.edit, now, 1));
        assert_eq!(certificate_key(&old), certificate_key(&new), "{now}");
        let cold = run(&new, None);
        let (was, is) = (summary(&cold_old, e.callee), summary(&cold, e.callee));
        assert_eq!(
            format!("{was:?}") == format!("{is:?}"),
            e.summary,
            "{now}: `{}`'s summary",
            e.callee
        );
        assert_eq!(cold.diags.is_empty(), e.reads, "{now}: {:?}", cold.diags);
        let warm = run(&new, Some(&certs));
        let reused = crate::check::report(&new, Some((Prior::Program(&old), &replayed)), None)
            .expect("uncancelled");
        for (r, from) in [(&warm, "certificates"), (&reused, "a report of replays")] {
            assert_eq!(said(r, &new), said(&cold, &new), "{now}, from {from}");
            assert!(rechecked(r, e.callee), "{now}: `{}` from {from}", e.callee);
            assert_eq!(
                !rechecked(r, e.caller),
                e.reads,
                "{now}: `{}` from {from}",
                e.caller
            );
        }
    }
}

/// A body's `const` reads and `unsafe` blocks (`Program::const_refs`, `Program::unsafes`) are
/// facts of its syntax, which its unit's key holds: moving a read and adding a block, or removing
/// the last of each, keeps the declarations' key, checks the edited functions again and replays
/// the rest, the report the edited program's cold one.
#[test]
fn const_reads_and_unsafe_blocks_are_their_bodies() {
    let old = program(BODY_FACTS);
    let (_, certs, _) = kept(&old);
    assert_eq!((old.const_refs.len(), old.unsafes.len()), (1, 1));
    for e in BODY_EDITS {
        let src = (e.writes.iter()).fold(BODY_FACTS.to_string(), |s, (a, b)| s.replacen(a, b, 1));
        let new = program(&src);
        assert_eq!((new.const_refs.len(), new.unsafes.len()), e.left, "{src}");
        assert!(old.const_refs != new.const_refs, "{src}");
        assert_eq!(certificate_key(&old), certificate_key(&new), "{src}");
        let warm = run(&new, Some(&certs));
        assert_eq!(said(&warm, &new), said(&run(&new, None), &new), "{src}");
        for f in e.again {
            assert!(rechecked(&warm, f), "{src}: `{f}` replayed");
        }
        for f in e.replays {
            assert!(!rechecked(&warm, f), "{src}: `{f}` checked again");
        }
    }
}

/// A length spelled with a `const` keys as spelled, though `==` takes it by value (every type a
/// check prints spells it): in a body it is the body's, checked again, in a declaration the
/// declarations' key. Without `Program::const_refs` in that key, only the declaration's own
/// text tells the spellings apart.
#[test]
fn a_length_keys_as_it_is_spelled() {
    let old = program(SPELLED);
    let (_, certs, _) = kept(&old);
    let body = program(&SPELLED.replacen("count<Array[N] u8>", "count<Array[4] u8>", 1));
    assert!(old.fns == body.fns, "a length compares by its value");
    assert_eq!(certificate_key(&old), certificate_key(&body));
    let warm = run(&body, Some(&certs));
    assert_eq!(said(&warm, &body), said(&run(&body, None), &body));
    assert!(
        rechecked(&warm, "make") && !rechecked(&warm, "count") && !rechecked(&warm, "main"),
        "rechecked {:?}",
        warm.rechecked
    );
    let decl = program(&SPELLED.replacen("b: &Array[N] u8", "b: &Array[4] u8", 1));
    assert!(old.fns == decl.fns, "a length compares by its value");
    assert_ne!(certificate_key(&old), certificate_key(&decl));
    let cold = run(&decl, None);
    let warm = run(&decl, Some(&certs));
    assert_eq!(said(&warm, &decl), said(&cold, &decl));
    assert_eq!(warm.rechecked, cold.rechecked);
}
