//! Incremental re-checking (docs/research/ide.md S4): `Analysis::reanalyse` reuses every
//! instance check whose key (its unit's declaration, the declarations it may read, and the
//! values of the summaries, divergence and drop-glue memo it read) is unchanged. Its report equals a cold
//! check's, and only the edited instances and those that read something that changed are
//! checked again. Tier: `check` (`cargo test`). The corpus-wide sweeps are their own
//! case-per-worker binary, `tests/incremental/sweep.rs`.

mod common;

use std::collections::BTreeSet;
use std::path::Path;

use common::incremental::{Shown, edit, edit_cold, func, insert_in, readers, same};
use weir::Analysis;
use weir::check::{Read, Rule, UnitName};

/// A loop that comes round (R-NoAmbient clause 4: `loop { break }` does not).
const MAY_DIVERGE: &str = "loop { if true { break } else { () } };";

/// `examples/core/kvd.w`: a dead `let` in `oldest` rechecks `oldest` alone; a `loop` in `from_bytes`
/// makes it diverge, so its readers, transitively, are rechecked and nothing else is.
#[test]
fn kvd_edits_recheck_the_edited_function_and_its_readers() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/core/kvd.w");
    let src = std::fs::read_to_string(path).expect("kvd.w");
    let an = Analysis::new("kvd.w", &src);
    let report = an.report().expect("parses");
    // A program with `const`s checks in rounds, so the last round may reuse earlier ones.
    let checks = report.rechecked.len() + report.reused;
    let dead = insert_in(&an, &src, "oldest", "let _e = 0;");
    let looping = insert_in(&an, &src, "from_bytes", MAY_DIVERGE);
    let run = edit(an, "kvd.w", &src, &dead).expect("same as cold");
    assert_eq!(
        run.rechecked,
        BTreeSet::from([UnitName::Fn("oldest".into())])
    );
    assert!(
        run.reused > 0 && run.reused < checks,
        "reused {} of {checks}",
        run.reused
    );
    let run = edit_cold("kvd.w", &src, &looping).expect("same as cold");
    let bytes = UnitName::Fn("from_bytes".into());
    let may = readers(&run.reads, std::slice::from_ref(&bytes));
    assert!(run.rechecked.contains(&bytes) && run.rechecked.len() > 1);
    assert!(
        run.rechecked.is_subset(&may),
        "{:?} ⊄ {may:?}",
        run.rechecked
    );
    assert!(run.reused > 0);
}

/// A call chain `main` → `top` → `mid` → `leaf` beside `other`: a summary change in `leaf`
/// (it may now diverge) rechecks `leaf`, `mid`, `top` and `main`, never `other`.
#[test]
fn a_summary_change_rechecks_the_callers_that_read_it() {
    let src = "fn leaf() -> Int { 1 }\nfn mid() -> Int { leaf() }\nfn top() -> Int { mid() }\nfn other() -> Int { 2 }\nfn main() -> Int { top() +% other() }\n";
    let an = Analysis::new("chain.w", src);
    let edited = insert_in(&an, src, "leaf", MAY_DIVERGE);
    let run = edit(an, "chain.w", src, &edited).expect("same as cold");
    let want: BTreeSet<UnitName> = ["leaf", "mid", "top", "main"].map(func).into();
    assert_eq!(run.rechecked, want);
    // `main` reads `leaf` only through the divergence call graph (`main` → `top` → `mid`).
    let leaf = Read::Unit(func("leaf"));
    assert!(run.reads[&func("main")].contains(&leaf), "{:?}", run.reads);
}

/// A store into a local named `r` in another function changes no check of `main`: `main`'s
/// closure captures its own borrow `r`, which only writes of `main` can re-point (clause 17).
/// The store into `other`'s `r` leaves `main`'s check as it was: reused, and equal to a cold
/// one.
#[test]
fn a_store_into_a_same_named_local_elsewhere_leaves_a_closure_check_unchanged() {
    let src = "fn other() -> Int { 2 }\n\nfn main() -> Int {\n    let c = 0;\n    let r = &mut c;\n    let f = || -> Unit {\n        *r = 1;\n        ()\n    };\n    f();\n    c\n}\n";
    let edited = src.replace(
        "fn other() -> Int { 2 }",
        "fn other() -> Int { let r = 0; r = 1; r }",
    );
    let run = edit_cold("closure.w", src, &edited).expect("same as cold");
    assert!(
        !run.rechecked.contains(&func("main")),
        "{:?}",
        run.rechecked
    );
}

/// A cold check's rounds run an instance again only when a summary it used changed (core.md
/// §3.7, *Rounds*). A caller waits for the functions its body calls, so along a chain of calls
/// each runs once, whatever its callees' summaries say. On a cycle none can: `pong` learns
/// from `ping`'s first check that it may panic, and runs again, while `main`, outside the cycle,
/// waits. Rounds compare summaries by value (`Summary`'s equality). Decisions 347, 16422.
#[test]
fn a_cold_check_reruns_only_the_readers_of_a_changed_summary() {
    let runs = |an: &Analysis, n: &str| {
        let r = an.report().expect("parses");
        r.rechecked.iter().filter(|r| **r == func(n)).count()
    };
    let an = Analysis::new("g.w", "pub fn g() -> Int { 1 }\nfn main() -> Int { g() }\n");
    assert_eq!(runs(&an, "main"), 1);
    let src = "effect Cell { tail op get() -> Int; }\nhandler C(n: Int) for Cell { tail get() { self.n } }\nstruct W: destruct { n: Int } drop[c: Cell] { let k = c.get(); () }\nfn leaf[io: Io]() -> Int { io.readable(); 1 }\nfn mid[io: Io]() -> Int { leaf[io]() }\nfn user[c: Cell]() -> Unit { let w = W { n: 1 }; destroy[c] w }\nfn main() -> Int { with c = C(1) { user[c]() }; with io = LocalExecutor { mid[io]() } }\n";
    let an = Analysis::new("glue.w", src);
    assert!(an.report().expect("parses").diags.is_empty());
    for f in ["leaf", "mid", "main"] {
        assert_eq!(runs(&an, f), 1, "{f}");
    }
    let src = "fn ping[p: Panic](n: Int) -> Int { if n > 9 { p.panic(\"x\") } else { pong[p](n +% 1) } }\nfn pong[p: Panic](n: Int) -> Int { ping[p](n) }\nfn main[p: Panic]() -> Int { pong[p](3) }\n";
    let an = Analysis::new("cycle.w", src);
    assert!(an.report().expect("parses").diags.is_empty());
    assert!(runs(&an, "pong") > 1);
    assert_eq!(runs(&an, "main"), 1);
}

/// A `with` learns of its handler's clauses only through the handler's summary (`WithFacts`)
/// and its declaration: a clause-body edit that leaves the summary alone rechecks the handler
/// alone, even one that now writes the state (R-SharedState is the handler's own error, never
/// the `with`'s); one that changes the summary (the clause may now diverge) rechecks the handler
/// and the code whose `with` reads it, never the rest. 339, 342, 647.
#[test]
fn a_handler_clause_edit_rechecks_the_handler_and_the_withs_reading_its_facts() {
    let src = "effect E { tail op ping() -> Unit; }\nhandler H(n: Int) for E shared { tail ping() { let m = self.n; } }\nfn other() -> Int { 2 }\nfn main() -> Unit {\n    with h = H(0) { h.ping() }\n}\n";
    let handler = UnitName::Handler("H".into());
    for edit in ["let m = self.n +% 1;", "self.n = self.n +% 1"] {
        let quiet = src.replace("let m = self.n;", edit);
        let run = edit_cold("h.w", src, &quiet).expect("same as cold");
        assert_eq!(run.rechecked, BTreeSet::from([handler.clone()]), "{edit}");
        assert!(run.reused > 0);
    }
    let writes = src.replace("let m = self.n;", "self.n = self.n +% 1");
    let run = edit_cold("h.w", src, &writes).expect("same as cold");
    assert!(run.cold_diags().iter().any(|d| d.rule == Rule::SharedState));
    assert!(!run.cold_diags().iter().any(|d| d.rule == Rule::Spawn));
    let diverges = src.replace("let m = self.n;", "loop {}");
    let run = edit_cold("h.w", src, &diverges).expect("same as cold");
    assert!(run.rechecked.contains(&handler) && run.rechecked.contains(&func("main")));
    assert!(
        !run.rechecked.contains(&func("other")),
        "{:?}",
        run.rechecked
    );
}

/// A `with` reads which `self` fields its handler's `finally` names from the body, outside the
/// handler's summary (R-Migrate's pending cleanup): reading `self.c` through an alias makes
/// the `finally` read nothing by name, which `main` must see (decision 340, found by the
/// mutation differential on `reject/R-migrate-finally-callee`).
#[test]
fn a_finally_edit_rechecks_the_with_that_reads_its_names() {
    let src = "effect X { tail op x() -> Unit; }\nhandler G[fr: Free](c: Rc[_] Int) for X shared {\n    tail x() { () }\n    finally {\n        let v = *self.c;\n        let c = self.c;\n        destroy[fr] c;\n        ()\n    }\n}\nfn wait() -> Unit { with io = WorkStealing { io.readable() } }\nfn main[al: Alloc, fr: Free]() -> Unit { with g = G[fr](rc[al](1)) { wait() } }\n";
    let aliased = src.replace(
        "let v = *self.c;",
        "let mza1 = self;\n        let v = *mza1.c;",
    );
    let run = edit_cold("g.w", src, &aliased).expect("same as cold");
    assert!(run.rechecked.contains(&func("main")), "{:?}", run.rechecked);
    assert!(
        !run.rechecked.contains(&func("wait")),
        "{:?}",
        run.rechecked
    );
}

/// R-FrameAlloc reads the call graph's cycles (`same_cycle`) outside summaries and divergence:
/// an edit to `k` alone, which already loops, closes a cycle through `f`'s suspending call of
/// `h`, whose summary it leaves alone, so `f` must be checked again for its read of the cycle
/// (decision 353). `f` reads `g`'s pair first, so a read is recorded per pair.
#[test]
fn an_edit_closing_a_suspending_cycle_rechecks_the_caller() {
    let src = "effect Y { once op y() -> Unit; }\nhandler G for Y { once y() cont k { resume k(()) } }\nfn g[c: Y]() -> Unit { c.y() }\nfn k() -> Unit { loop { break }; () }\nfn h[c: Y]() -> Unit { loop { break }; c.y(); k() }\nfn f() -> Unit { with c = G { g[c](); h[c]() } }\nfn main() -> Unit { f() }\n";
    let an = Analysis::new("cyc.w", src);
    assert!(an.report().expect("parses").diags.is_empty());
    let edited = insert_in(&an, src, "k", "if coin() { f() } else { () };");
    let run = edit(an, "cyc.w", src, &edited).expect("same as cold");
    assert!(run.cold_diags().iter().any(|d| d.rule == Rule::FrameAlloc));
    assert!(run.rechecked.contains(&func("f")), "{:?}", run.rechecked);
}

/// `const`s (decision 347's memo over decisions 464-468): `reader` reads `N`, which `base`
/// computes, and `other` reads `M`. An edit of a `const`'s value rechecks the code that reads it
/// (its value is in their bodies) and nothing else, as does an edit of what an initialiser
/// reaches; an edit outside every initialiser's reach reuses the values and rechecks the edited
/// function alone. Each rechecked unit reads an edited one along `Report::reads`, where a unit
/// reads the initialisers of the `const`s it names. A `const`'s type and a function's signature
/// are declarations: edits to them must equal a cold check, which rejects them (found by the
/// mutation pass, decision 464).
#[test]
fn const_edits_recheck_their_readers_only() {
    let src = "pub fn base() -> u8 { 3u8 }\nconst N: u8 = base();\nconst M: u8 = 4u8;\npub fn reader() -> u8 { N }\npub fn other() -> u8 { M }\nfn main() -> u8 { reader() +% other() }\n";
    let rechecks = |edited: String, want: &[&str]| {
        let run = edit_cold("c.w", src, &edited).expect("same as cold");
        let want: BTreeSet<UnitName> = want.iter().map(|n| func(n)).collect();
        assert_eq!(run.rechecked, want, "{edited}");
        let may = readers(&run.reads, &run.edited);
        assert!(run.rechecked.is_subset(&may), "{edited}: {may:?}");
    };
    rechecks(src.replace("= 4u8;", "= 5u8;"), &["other"]);
    rechecks(src.replace("{ 3u8 }", "{ 6u8 }"), &["reader"]);
    rechecks(src.replace("{ 3u8 }", "{ let _e = 0; 3u8 }"), &["reader"]);
    rechecks(
        src.replace("reader() +% other()", "other() +% reader()"),
        &["main"],
    );
    for edited in [
        src.replace("= 4u8;", "= true;"),
        src.replace("const M: u8 = 4u8;", "const M: u16 = 4u16;"),
        src.replace("fn reader() -> u8", "fn reader() -> u16"),
    ] {
        let run = edit_cold("c.w", src, &edited).expect("same as cold");
        assert!(!run.cold_diags().is_empty(), "{edited}");
    }
}

/// A `const` that sizes a field is re-evaluated after an edit of its initialiser that keeps its
/// value and moves where the item, so its implicit capabilities' spans, end: the round that
/// evaluates it parses the field as `Array[0] u8`, other declarations than the analysis before the
/// edit, so it reuses none of its checks, but the program's check, whose declarations are those
/// again, reuses them all but the edited initialiser's (`comptime::evaluate` keeps the earlier
/// analysis's check until a parse has its declarations; `check::same_declarations`).
#[test]
fn a_value_kept_through_a_round_of_other_declarations_reuses_the_checks_before_it() {
    let src = "const N: usize = 4usize;\nstruct S: forget { b: Array[N] u8 }\nfn reader() -> usize { N }\nfn main() -> usize { reader() }\n";
    let edited = src.replace("= 4usize;", "= 2usize +% 2usize;");
    let run = edit_cold("c.w", src, &edited).expect("same as cold");
    assert!(run.same_declarations);
    assert_eq!(run.rechecked, BTreeSet::from([UnitName::Const("N".into())]));
}

/// A byte length spelled with a `const` and with its value are equal types (`Len` compares by
/// value) but print differently: an edit changing only the spelling rechecks every check that
/// may print it, so the messages equal a cold check's.
#[test]
fn a_length_respelled_with_its_value_rechecks_what_prints_it() {
    let decl = "const N: usize = 4usize;\nfn take(b: Array[N] u8) -> Unit { () }\nfn main() -> Unit { take(true) }\n";
    let body = "const N: usize = 4usize;\nfn main() -> Unit { let b: Array[N] u8 = true; () }\n";
    for src in [decl, body] {
        let edited = src.replace("Array[N] u8", "Array[4] u8");
        let run = edit_cold("c.w", src, &edited).expect("same as cold");
        assert!(!run.cold_diags().is_empty(), "{edited}");
    }
}

/// An edit of a declaration that keeps every function's declaration, body and start equal
/// (`x: Int` to `x: u64`) rechecks the function reading it: `main` reads the field and is
/// checked again (found by the mutation pass, `memo::reusable`).
#[test]
fn a_declaration_edit_keeping_every_function_rechecks_its_reader() {
    let src = "struct S: forget { x: Int }\nfn main() -> Int { let s = S { x: 1 }; s.x }\n";
    let edited = src.replace("x: Int", "x: u64");
    let run = edit_cold("s.w", src, &edited).expect("same as cold");
    assert!(run.rechecked.contains(&func("main")), "{edited}");
    assert!(!run.cold_diags().is_empty(), "{edited}");
}

/// An extern's check is reused when its declaration and body are unchanged, and only then
/// (found by the mutation pass, `memo::reusable`).
#[test]
fn an_extern_is_rechecked_when_its_body_changes_only() {
    let src = "extern \"C\" fn e(n: Int) -> Int { n +% 1 }\npub fn other() -> Int { 2 }\nfn main() -> Int { e(1) +% other() }\n";
    let run = edit_cold("e.w", src, &src.replace("{ 2 }", "{ 3 }")).expect("same as cold");
    assert_eq!(run.rechecked, BTreeSet::from([func("other")]));
    let edited = src.replace("n +% 1", "n +% z");
    let run = edit_cold("e.w", src, &edited).expect("same as cold");
    assert_eq!(
        run.rechecked,
        BTreeSet::from([UnitName::Extern("e".into())])
    );
    assert!(!run.cold_diags().is_empty(), "{edited}");
}

/// A function's `requires` is part of its declaration, though its signature is unchanged:
/// narrowing it rechecks the caller, whose argument no longer meets it (found by the mutation
/// pass, `memo::same_fn`'s `&&` before the bound and `requires` comparison).
#[test]
fn a_requires_edit_rechecks_the_caller() {
    let src =
        "fn f(i: usize) -> usize requires i < 10usize { i }\nfn main() -> usize { f(3usize) }\n";
    let edited = src.replace("i < 10usize", "i < 2usize");
    let run = edit_cold("r.w", src, &edited).expect("same as cold");
    assert!(!run.same_declarations, "{edited}");
    assert!(run.rechecked.contains(&func("main")), "{edited}");
    assert!(!run.cold_diags().is_empty(), "{edited}");
}

/// A clause edit moving its `resume` out of tail position (`*self.q = 5` → `*resume k(()) = 5`,
/// a W-Type) makes the `with`'s instance run code at its exits that writes through the `&mut`
/// its state holds (`runs_at_exit`, R-Loan clause 15), which `main`'s R-Loan blames a second
/// time; the handler's summary is unchanged, so a key without the clause syntax a `with` reads
/// (`with_syntax`) reused `main`'s check with one blame (found by the mutation sweep, decision
/// 9997).
#[test]
fn a_clause_edit_moving_a_resume_out_of_tail_position_rechecks_the_with() {
    let src = "effect Pk2 {\n    tail op peek() -> &Int;\n}\n\nhandler HS(mut h: &mut Int) for Pk2 shared {\n    tail peek() { &*self.h }\n}\n\neffect Y {\n    linear op wait() -> Unit;\n}\n\nhandler HY(mut q: &mut Int) for Y {\n    linear wait() cont k {\n        *self.q = 5;\n        resume k(())\n    }\n}\n\nfn main() -> Int {\n    let n = 1;\n    let r = &mut n;\n    with y = HY(r) {\n        with a = HS(r) {\n            let p = a.peek();\n            y.wait();\n            *p\n        }\n    }\n}\n";
    let edited = src.replace("*self.q = 5;", "*resume k(()) = 5;");
    let run = edit_cold("m.w", src, &edited).expect("same as cold");
    assert!(!run.same_declarations, "{edited}");
    assert!(!run.cold_diags().is_empty(), "{edited}");
}

/// The program's check reuses an evaluation round's check of `f`, whose body spells `Array[N] u8`,
/// when the values written since that round leave `N` as it was: a length and a fact term in a
/// declaration (`requires i < N`) that read the same value change nothing (found by the
/// mutation pass, `memo::refilled`).
#[test]
fn a_round_check_whose_lengths_and_facts_kept_their_values_is_reused() {
    let src = "const N: usize = 4usize;\nfn f() -> usize { let b: Array[N] u8 = array_repeat(0u8, N); bytes_len(array_view(&b)) }\nconst M: usize = f();\nfn g(i: usize) -> usize requires i < N { i }\nfn main() -> usize { M +% g(0usize) }\n";
    let an = Analysis::new("c.w", src);
    let r = an.report().expect("parses");
    assert!(r.diags.is_empty(), "{:?}", r.diags);
    assert!(
        r.reused > 0 && !r.rechecked.contains(&func("f")),
        "{:?}",
        r.rechecked
    );
}

/// A `const` evaluated through a `canon` declaration runs again when only that `canon` changes:
/// its reuse key reads every item its reach meets, canons included (`comptime::reads_of`).
#[test]
fn a_canon_edit_reevaluates_the_consts_reaching_it() {
    let src = "effect Num<Self_> { tail op num(__self: &Self_) -> Int; }\nhandler A for Num<Int> { tail num(__self: &Int) { 1 } }\nhandler G<T> for Num<T> { tail num(__self: &T) { 2 } }\ncanon Num<Int> = A;\ncanon Num<Bool> = G<Bool>;\nfn get<T: canon(Num)>(x: &T) -> Int { with h = canon Num<T> { h.num(x) } }\nfn pick() -> Int { let i = 1; let d = with h = A { 0 }; get<Int>(&i) }\nconst X: Int = pick();\nfn main() -> Int { X }\n";
    let edited = src.replace("canon Num<Int> = A;", "canon Num<Int> = G<Int>;");
    let evals = |an: &Analysis| -> Vec<String> {
        (an.program().expect("parses").consts.iter())
            .map(|c| format!("{} = {:?}", c.name, c.eval))
            .collect()
    };
    let before = Analysis::new("canon.w", src);
    let cold = evals(&Analysis::new("canon.w", &edited));
    assert_ne!(evals(&before), cold, "the edit changes `X`");
    let warm = (before
        .reanalyse(
            "canon.w",
            &edited,
            &weir::package::FsLoader,
            Default::default(),
            None,
        )
        .ok())
    .expect("uncancelled");
    assert_eq!(evals(&warm), cold);
}

/// What a `canon` declaration's braces name runs wherever a generic caller calls what it runs for
/// (R-Override), which no check of the caller reads: a `const` through one runs again when a
/// declaration comes to name a function, when it names none any more, and when that one changes.
#[test]
fn an_override_edit_reevaluates_the_consts_through_a_generic_caller() {
    let own = "effect Num<Self_> { tail op num(__self: &Self_) -> Int row {}; }\nfn Num__two<Self_: canon(Num)>(x: &Self_) -> Int { with h = canon Num<Self_> { h.num(x) } }\nhandler A for Num<Int> shared { tail num(__self: &Int) { 1 } }\nfn Num__Int__two(x: &Int) -> Int { 7 }\ncanon Num<Int> = A { Num__two = Num__Int__two };\nfn get<T: canon(Num)>(x: &T) -> Int { Num__two<T>(x) }\nfn pick() -> Int { let i = 1; get<Int>(&i) }\nconst X: Int = pick();\nfn main() -> Int { X }\n";
    let none = own.replace(" { Num__two = Num__Int__two }", "");
    let other = own.replace("{ 7 }", "{ 8 }");
    let evals = |an: &Analysis| format!("{:?}", an.program().expect("parses").consts[0].eval);
    let values = [&none, own, &other].map(|s| evals(&Analysis::new("over.w", s)));
    assert!(
        values[0] != values[1] && values[1] != values[2],
        "{values:?}"
    );
    for (from, to, value) in [
        (none.as_str(), own, &values[1]),
        (own, none.as_str(), &values[0]),
        (own, other.as_str(), &values[2]),
    ] {
        edit_cold("over.w", from, to).expect("same as cold");
        let warm = (Analysis::new("over.w", from))
            .reanalyse(
                "over.w",
                to,
                &weir::package::FsLoader,
                Default::default(),
                None,
            )
            .ok()
            .expect("uncancelled");
        assert_eq!(&evals(&warm), value);
    }
}

/// An effect-generic handler's instances (surface.md §3) count their spans from the surface item
/// holding the `with` that first installs them, as every elaborated item does: a line shift above
/// them rechecks nothing (`emit_instances`' anchor; the surface line-shift sweep checks every
/// case, but the mutation pass skips sweeps). The `with` is in a later item of a case file, and
/// in the first item, after the one `use`, of the program here.
#[test]
fn a_surface_line_shift_reuses_an_effect_generic_instance_check() {
    let case = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/surface/accept/A-generic-handler-two-effects.weir");
    let first = "use std::effect::{Op};\nfn main() -> Int {\n    with Notes { with Traced::<Log> { note(1) } };\n    0\n}\n\
        effect Log { fn note(n: Int); }\n\
        handler Traced<E: effect>: shared for E with E { fn _<A, R>(op: Op, args: A) -> R { forward(args) } }\n\
        handler Notes: shared for Log { fn note(n) { () } }\n";
    let loader = weir::package::FsLoader;
    let programs = [
        (
            case.display().to_string(),
            std::fs::read_to_string(&case).expect("the case"),
        ),
        ("first.weir".to_string(), first.to_string()),
    ];
    for (name, src) in programs {
        let an = Analysis::new_surface(&name, &src, &loader);
        assert!(an.report().is_ok_and(|r| r.diags.is_empty()), "{name}");
        let warm = (an
            .reanalyse(
                &name,
                &format!("\n{src}"),
                &loader,
                Default::default(),
                None,
            )
            .ok())
        .expect("uncancelled");
        let rechecked = &warm.report().expect("elaborated").rechecked;
        assert!(rechecked.is_empty(), "{name}: rechecked {rechecked:?}");
    }
}

/// A row instance's effect counts its ops' spans from the trait's own anchor (decision 5025;
/// `rows::instantiate`), so a line shift above the program rechecks nothing: an op span left
/// file-absolute, or counted wrongly from the anchor, moves with the shift and fails
/// `memo::changed` for every unit reading the instance. The surface line-shift sweep checks every
/// case, but the mutation pass skips sweeps. The trait is a later item of the case file, and
/// the first item of the program here, its anchor at offset 0.
#[test]
fn a_surface_line_shift_reuses_a_row_instance_check() {
    let case = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/surface/accept/A-closure-holder-returned.weir");
    let first = "trait Pull {\n    row E;\n\n    fn pull(&mut self) -> Int with Self::E;\n}\n\n\
        struct Ones {}\n\n\
        impl Pull for Ones {\n    fn pull(&mut self) -> Int {\n        1\n    }\n}\n\n\
        fn twice<P: Pull>(p: &mut P) -> Int with P::E {\n    p.pull() +% p.pull()\n}\n\n\
        fn main() -> Int {\n    let o = Ones {};\n    twice(&mut o)\n}\n";
    let loader = weir::package::FsLoader;
    let programs = [
        (
            case.display().to_string(),
            std::fs::read_to_string(&case).expect("the case"),
        ),
        ("first.weir".to_string(), first.to_string()),
    ];
    for (name, src) in programs {
        let an = Analysis::new_surface(&name, &src, &loader);
        assert!(an.report().is_ok_and(|r| r.diags.is_empty()), "{name}");
        let warm = (an
            .reanalyse(
                &name,
                &format!("\n{src}"),
                &loader,
                Default::default(),
                None,
            )
            .ok())
        .expect("uncancelled");
        let rechecked = &warm.report().expect("elaborated").rechecked;
        assert!(rechecked.is_empty(), "{name}: rechecked {rechecked:?}");
    }
}

/// An edit of an extern's declaration that keeps whether it has a body (its row here) is a new
/// declaration, so no check from before it is reused (decision 6321; `memo::same_extern`'s `&&`
/// before the body comparison).
#[test]
fn an_extern_row_edit_is_a_declaration_edit() {
    let src = "extern \"C\" fn g(n: Int) -> Int with {} { n }\nfn main() -> Int { g(1) }\n";
    let edited = src.replace("with {}", "with {halt}");
    let run = edit_cold("x.w", src, &edited).expect("same as cold");
    assert!(!run.same_declarations, "{edited}");
}

/// The analysis a language server makes of `src` (std's modules loaded whole, read as headers
/// when `headers`, else with their bodies), then of `edited` reusing it: the units it checked
/// again and how many checks it ran, after asserting that its report is a cold analysis's.
fn lsp_edit(name: &str, src: &str, edited: &str, headers: bool) -> (BTreeSet<UnitName>, usize) {
    let opts = weir::surface::LoadOptions {
        headers,
        library: false,
        imports: false,
        std: weir::surface::StdLoad::Whole,
        partial: weir::surface::Partial::Kept,
        blessing: false,
    };
    let loader = weir::package::FsLoader;
    let an = Analysis::load(name, src, &loader, opts);
    assert!(an.report().is_ok_and(|r| r.diags.is_empty()), "{name}");
    let warm = (an.reanalyse(name, edited, &loader, opts, None).ok()).expect("uncancelled");
    let cold = Analysis::load(name, edited, &loader, opts);
    let shown = Shown::of(
        cold.report().expect("elaborates"),
        cold.program().expect("parses"),
    );
    let report = warm.report().expect("elaborates");
    same(&shown, report, warm.program().expect("parses")).expect("same as cold");
    (
        report.rechecked.iter().cloned().collect(),
        report.rechecked.len(),
    )
}

/// A std-using program as a language server analyses it, after a body edit that changes the
/// body's length and after declaration edits: the latency guard, in units checked again. A
/// function's return and bound spans, the whole item when none is written, once made every
/// such body edit a new environment, so it reused no check (round r11717).
#[test]
fn an_lsp_edit_rechecks_the_edited_units_and_their_readers_only() {
    let src = "use std::heap::{BinaryHeap};\nuse std::map::{HashMap};\n\nstruct Unused {\n    x: u64,\n}\n\nfn bit(c: Bool, k: usize) -> usize {\n    if c { k } else { 0 }\n}\n\nfn count() -> usize with Alloc {\n    let m: HashMap<u64, u64> = HashMap::new();\n    for i in 0..8u64 { m.insert(i, i) };\n    let h: BinaryHeap<u64> = BinaryHeap::new();\n    h.push(3);\n    bit(m.len() == 8, 1) +% bit(h.pop() == Some(3), 2)\n}\n\npub fn other() -> usize {\n    7\n}\n\nfn main() -> usize with Alloc {\n    count() +% other()\n}\n";
    let body = src.replace("    7\n", "    7 +% 10\n");
    assert_eq!(
        lsp_edit("guard.weir", src, &body, true),
        (BTreeSet::from([func("other")]), 1)
    );
    let unread = src.replace("x: u64", "x: u32");
    assert_eq!(
        lsp_edit("guard.weir", src, &unread, true),
        (BTreeSet::new(), 0)
    );
    let read = src.replace(
        "k: usize) -> usize {\n    if c { k }",
        "j: usize) -> usize {\n    if c { j }",
    );
    assert_eq!(
        lsp_edit("guard.weir", src, &read, true),
        (BTreeSet::from([func("bit"), func("count")]), 3)
    );
}

/// What an edit makes unused is warned of after it and what it uses again is not, a reanalysis
/// reporting the warnings a cold analysis does (design decision 91): a binder, an import and a
/// private function, through body-only edits whose checks the memo reuses where it can.
#[test]
fn an_edit_adds_and_clears_unused_warnings_as_a_cold_analysis_does() {
    let opts = weir::surface::LoadOptions {
        headers: true,
        library: false,
        imports: false,
        std: weir::surface::StdLoad::Whole,
        partial: weir::surface::Partial::Kept,
        blessing: false,
    };
    let loader = weir::package::FsLoader;
    let warnings = |an: &Analysis| -> Vec<(String, u32)> {
        (weir::diagnostics::collect(an, weir::diagnostics::Scope::Check).iter())
            .filter(|d| !d.is_error())
            .map(|d| (d.code.name().to_string(), d.primary.line))
            .collect()
    };
    let src = "use std::cmp::{max};\n\nfn twice(x: Int) -> Int {\n    let y = x;\n    y +% y\n}\n\nfn helper() -> Int {\n    1\n}\n\nfn main() -> Int {\n    max(twice(1), helper())\n}\n";
    let unused =
        (src.replace("    y +% y", "    x +% x")).replace("max(twice(1), helper())", "twice(1)");
    let an = Analysis::load("lint.weir", src, &loader, opts);
    assert_eq!(warnings(&an), []);
    let warm = (an.reanalyse("lint.weir", &unused, &loader, opts, None).ok()).expect("uncancelled");
    let cold = Analysis::load("lint.weir", &unused, &loader, opts);
    let want = [
        ("S-UnusedImport".to_string(), 1),
        ("S-UnusedVar".to_string(), 4),
        ("S-UnusedItem".to_string(), 8),
    ];
    assert_eq!(
        (warnings(&warm), warnings(&cold)),
        (want.to_vec(), want.to_vec())
    );
    let back = (warm.reanalyse("lint.weir", src, &loader, opts, None).ok()).expect("uncancelled");
    assert_eq!(warnings(&back), []);
}

/// An edit of a declaration no check reads reuses every check; one of a declaration a body
/// reads rechecks that body and nothing else (`memo::readers`).
#[test]
fn a_declaration_edit_rechecks_only_the_checks_reading_it() {
    let src = "struct U: forget { x: Int }\nstruct S: forget { x: Int }\nfn other() -> Int { 2 }\nfn main() -> Int { let s = S { x: 1 }; s.x +% other() }\n";
    let unread = src.replace("struct U: forget { x: Int }", "struct U: forget { x: u64 }");
    let run = edit_cold("u.w", src, &unread).expect("same as cold");
    assert!(!run.same_declarations && run.reused > 0, "{unread}");
    assert_eq!(run.rechecked, BTreeSet::new(), "{unread}");
    let read = src.replace("struct S: forget { x: Int }", "struct S: forget { x: u64 }");
    let run = edit_cold("u.w", src, &read).expect("same as cold");
    assert_eq!(run.rechecked, BTreeSet::from([func("main")]), "{read}");
    assert!(!run.cold_diags().is_empty(), "{read}");
}

/// A signature edit rechecks its callers, which read it, and not their callers, which read
/// only the callers' summaries, unchanged here.
#[test]
fn a_signature_edit_rechecks_its_callers_not_theirs() {
    let src = "fn leaf(n: Int) -> Int { n }\nfn mid() -> Int { leaf(1) }\nfn top() -> Int { mid() }\nfn main() -> Int { top() }\n";
    let edited = src.replace("leaf(n: Int) -> Int { n }", "leaf(m: Int) -> Int { m }");
    let run = edit_cold("s.w", src, &edited).expect("same as cold");
    assert_eq!(
        run.rechecked,
        BTreeSet::from([func("leaf"), func("mid")]),
        "{edited}"
    );
}

/// A type edited two declarations away from a body still rechecks it: `T`'s field type reaches
/// `main` through `S`, whose declaration names `T`, and `make`, whose declaration names `S`.
#[test]
fn a_declaration_edit_rechecks_through_the_declarations_naming_it() {
    let src = "struct T: forget { x: Int }\nstruct S: forget { t: T }\nfn make() -> S { S { t: T { x: 1 } } }\nfn other() -> Int { 2 }\nfn main() -> Int { let s = make(); s.t.x +% other() }\n";
    let edited = src.replace("{ x: Int }", "{ x: u64 }");
    let run = edit_cold("t.w", src, &edited).expect("same as cold");
    assert!(run.rechecked.contains(&func("main")), "{edited}");
    assert!(!run.rechecked.contains(&func("other")), "{edited}");
    assert!(!run.cold_diags().is_empty(), "{edited}");
}

/// The first call inside a canonical clause changes what its installer must reach even
/// when the effect and result are unchanged. Keep the caller's span fixed across the edit.
#[test]
fn a_canonical_body_gaining_or_losing_a_call_invalidates_its_installer() {
    let src = "effect Poke<Self_> { tail op poke() -> Int; }\nfn one() -> Int { 1 }\nhandler H for Poke<Int> { tail poke() { 1     } }\ncanon Poke<Int> = H;\nfn main() -> Int { with h = canon Poke<Int> { h.poke() } }\n";
    let call = src.replace("1     }", "one() }");
    for (a, b) in [(src, call.as_str()), (call.as_str(), src)] {
        let run = edit_cold("canon.w", a, b).expect("same as cold");
        assert!(run.cold_diags().is_empty());
        assert!(run.rechecked.contains(&func("main")));
        assert!(!run.rechecked.contains(&func("one")));
    }
}

/// Edits of a `const`'s type, a handler's field and a `canon`'s handler recheck the checks
/// that name them and keep the others.
#[test]
fn const_handler_and_canon_edits_recheck_their_readers() {
    let konst = "const M: u8 = 4u8;\nfn reader() -> u8 { M }\nfn other() -> Int { 2 }\nfn main() -> Int { other() }\n";
    let handler = "effect E { tail op get() -> Int; }\nhandler H(n: Int) for E { tail get() { self.n } }\nfn other() -> Int { 2 }\nfn main() -> Int { with h = H(1) { h.get() } +% other() }\n";
    let canon = "effect Poke<Self_> { tail op poke() -> Int; }\nhandler HA for Poke<Int> { tail poke() { 1 } }\nhandler HB for Poke<Int> { tail poke() { 2 } }\ncanon Poke<Int> = HA;\nfn other() -> Int { 3 }\nfn main() -> Int { with hc = canon Poke<Int> { hc.poke() } +% other() }\n";
    for (src, from, to, reader) in [
        (
            konst,
            "const M: u8 = 4u8;",
            "const M: u16 = 4u16;",
            "reader",
        ),
        (handler, "H(n: Int)", "H(n: u8)", "main"),
        (canon, "= HA;", "= HB;", "main"),
    ] {
        let edited = src.replace(from, to);
        let run = edit_cold("k.w", src, &edited).expect("same as cold");
        assert!(run.reused > 0, "{edited}");
        assert!(run.rechecked.contains(&func(reader)), "{edited}");
        assert!(!run.rechecked.contains(&func("other")), "{edited}");
    }
}

/// A canonical adapter's check reads only whether its nested trait's bound lends (R-Canon
/// clause 3): an edit of code that check never reads reuses it.
#[test]
fn an_edit_outside_a_canonical_adapter_reuses_its_check() {
    let src = "effect Src<Self_> { tail op src(__self: &Self_) -> Int; }\nhandler SrcInt for Src<Int> { tail src(__self: &Int) { *__self } }\ncanon Src<Int> = SrcInt;\neffect Get<Self_> { tail op get(__self: &Self_) -> Int; }\nstruct Wrap<T>: destruct { inner: T }\nhandler GetWrap<T>[g: Src<T>] for Get<Wrap<T>> { tail get(__self: &Wrap<T>) { g.src(&__self.inner) } }\ncanon<T: canon(Src)> Get<Wrap<T>> = GetWrap<T>;\nfn other() -> Int { 3 }\nfn main() -> Int { let z = Wrap<Int> { inner: 4 }; with g = canon Get<Wrap<Int>> { g.get(&z) } +% other() }\n";
    let edited = src.replace("{ 3 }", "{ 4 }");
    let run = edit_cold("adapter.w", src, &edited).expect("same as cold");
    assert!(run.cold_diags().is_empty());
    assert_eq!(run.rechecked, BTreeSet::from([func("other")]));
}

/// An item added after the others moves none: it is new to the checks that name it, as a
/// `main` that named it before it was declared, and to no other (`memo::changed` pairs the
/// items by name in their file).
#[test]
fn an_added_item_rechecks_its_readers_only() {
    let src = "fn other() -> Int { 2 }\nfn main() -> Int { let u = U { x: 1 }; u.x +% other() }\n";
    let edited = format!("{src}struct U: forget {{ x: Int }}\n");
    let run = edit_cold("a.w", src, &edited).expect("same as cold");
    assert_eq!(run.rechecked, BTreeSet::from([func("main")]), "{edited}");
    assert!(run.cold_diags().is_empty(), "{edited}");
}

/// An item added before others moves each of them (every span of a moved item reads
/// otherwise), so they and their readers are checked again and an item before it is not; a
/// length a moved item spells is compared only where the item is in its place
/// (`memo::changed`, `memo::edit`).
#[test]
fn an_added_item_rechecks_the_items_it_moves() {
    let src = "fn other() -> Int { 2 }\nconst N: usize = 4usize;\nfn take(b: Array[N] u8) -> Unit { () }\nfn main() -> Int { take(true); 3 }\n";
    let edited = src.replace("const N", "fn added() -> Int { 1 }\nconst N");
    let old = Analysis::new("m.w", src);
    let new = Analysis::new("m.w", &edited);
    let edit = weir::check::declarations_edit(old.program().unwrap(), new.program().unwrap());
    assert_eq!(edit, weir::check::DeclEdit::InPlace, "{edited}");
    let run = edit_cold("m.w", src, &edited).expect("same as cold");
    assert!(
        run.reused > 0 && !run.rechecked.contains(&func("other")),
        "{edited}"
    );
    let moved = [func("take"), func("main"), UnitName::Const("N".into())];
    assert!(moved.iter().all(|u| run.rechecked.contains(u)), "{edited}");
}

/// An item removed from the end of its list changes the names it declared: each check whose
/// text writes one runs again, here `user`'s, whose local is spelled as the removed function
/// (`memo::changed` sees the removal although the new list is a prefix of the old).
#[test]
fn an_item_removed_last_rechecks_its_readers() {
    let src = "fn user() -> Int { let gone = 2; gone }\nfn main() -> Int { user() }\nfn gone() -> Int { 1 }\n";
    let edited = src.replace("fn gone() -> Int { 1 }\n", "");
    let run = edit_cold("r.w", src, &edited).expect("same as cold");
    assert!(run.rechecked.contains(&func("user")), "{:?}", run.rechecked);
    assert!(
        !run.rechecked.contains(&func("main")),
        "{:?}",
        run.rechecked
    );
}

/// A name declared twice in one file pairs no item with it: the edit reuses no check
/// (`DeclEdit::Whole`), as a cold check of the program it makes, which W-Name rejects.
#[test]
fn a_name_declared_twice_reuses_no_check() {
    let src = "fn other() -> Int { 2 }\nfn main() -> Int { other() }\n";
    let edited = format!("{src}fn other() -> Int {{ 3 }}\n");
    let old = Analysis::new("d.w", src);
    let new = Analysis::new("d.w", &edited);
    let edit = weir::check::declarations_edit(old.program().unwrap(), new.program().unwrap());
    assert_eq!(edit, weir::check::DeclEdit::Whole, "{edited}");
    let run = edit_cold("d.w", src, &edited).expect("same as cold");
    assert_eq!(run.reused, 0, "{edited}");
}

/// With std's items numbered first (surface.md §11), a declaration added to or removed from a
/// std-using program as a language server analyses it moves none of std's. One added after the
/// program's items moves none and no check reads it: every check is reused. One added before
/// them moves each, which are checked again, but none of std's. One removed rechecks what
/// read it and what came after it, not what came before (`memo::changed`).
#[test]
fn a_declaration_added_or_removed_keeps_std_checks() {
    let src = "use std::heap::{BinaryHeap};\nuse std::map::{HashMap};\n\nstruct Unused {\n    x: u64,\n}\n\nfn bit(c: Bool, k: usize) -> usize {\n    if c { k } else { 0 }\n}\n\nfn count() -> usize with Alloc {\n    let m: HashMap<u64, u64> = HashMap::new();\n    for i in 0..8u64 { m.insert(i, i) };\n    let h: BinaryHeap<u64> = BinaryHeap::new();\n    h.push(3);\n    bit(m.len() == 8, 1) +% bit(h.pop() == Some(3), 2)\n}\n\nfn other() -> usize {\n    7\n}\n\nfn main() -> usize with Alloc {\n    count() +% other()\n}\n";
    let after = format!("{src}\nstruct Added {{\n    x: u64,\n}}\n");
    assert_eq!(
        lsp_edit("added.weir", src, &after, true),
        (BTreeSet::new(), 0)
    );
    let before = src.replace(
        "struct Unused",
        "struct Added {\n    x: u64,\n}\n\nstruct Unused",
    );
    let (rechecked, _) = lsp_edit("added.weir", src, &before, true);
    let program = BTreeSet::from(["bit", "count", "other", "main"].map(func));
    assert_eq!(rechecked, program, "{before}");
    let removed = (src.replace("fn other() -> usize {\n    7\n}\n\n", ""))
        .replace("count() +% other()", "count()");
    assert_eq!(
        lsp_edit("added.weir", src, &removed, true).0,
        BTreeSet::from([func("main")])
    );
}

/// A std function's local spelled like the program's edited function is no read of it: the
/// edit rechecks the function and its caller, none of `std::map`'s checks (`memo::readers`).
#[test]
fn std_code_writing_a_program_name_as_a_local_reads_no_program_declaration() {
    let src = "use std::map::{HashMap};\n\nfn tags(n: u64) -> u64 {\n    n +% 1\n}\n\nfn count() -> u64 with Alloc {\n    let m: HashMap<u64, u64> = HashMap::new();\n    m.insert(1, tags(1));\n    tags(2)\n}\n\nfn main() -> u64 with Alloc {\n    count()\n}\n";
    let edited = src.replace(
        "tags(n: u64) -> u64 {\n    n +%",
        "tags(k: u64) -> u64 {\n    k +%",
    );
    assert_eq!(
        lsp_edit("tags.weir", src, &edited, false).0,
        BTreeSet::from([func("tags"), func("count")])
    );
}

/// A `const`'s type edit keeping its initialiser's text rechecks the initialiser, which now
/// returns another type (`memo::same_const`).
#[test]
fn a_const_type_edit_rechecks_its_initialiser() {
    let src = "fn f() -> u16 { 1u16 }\nconst M: u16 = f();\nfn other() -> Int { 2 }\nfn main() -> Int { other() }\n";
    let edited = src.replace("M: u16", "M: i16");
    let run = edit_cold("m.w", src, &edited).expect("same as cold");
    assert!(
        run.rechecked.contains(&UnitName::Const("M".into())),
        "{edited}"
    );
    assert!(!run.cold_diags().is_empty(), "{edited}");
}

/// Body edits of a trait `impl`'s method, of a provided method and of a handler's first clause
/// recheck their own unit only: a `canon`'s and a trait's spans cover those bodies, and a
/// clause starts after the clauses before it, and none of them is read by another unit's check
/// (`memo::same_canon`, `memo::same_effect`, `memo::same_handler`). The latency guard of round
/// r11717's review (its cases perfd/impl_eq, cdirs/trait_01, cdirs/trait_11, h/h3).
#[test]
fn trait_impl_provided_and_clause_body_edits_recheck_their_unit_only() {
    let impl_eq = "use std::cmp::{Eq, Ord, Order};\nuse std::heap::{BinaryHeap};\nuse std::map::{HashMap};\n\nstruct P {\n    x: u64,\n}\n\nimpl Eq for P {\n    fn eq(&self, o: &P) -> Bool {\n        self.x == o.x\n    }\n}\n\nimpl P {\n    fn get(&self) -> u64 {\n        self.x\n    }\n}\n\nfn bit(c: Bool, k: usize) -> usize {\n    if c { k } else { 0 }\n}\n\nfn count() -> usize with Alloc {\n    let m: HashMap<u64, u64> = HashMap::new();\n    for i in 0..8u64 { m.insert(i, i) };\n    let h: BinaryHeap<u64> = BinaryHeap::new();\n    h.push(3);\n    bit(m.len() == 8, 1) +% bit(h.pop() == Some(3), 2)\n}\n\nfn same() -> Bool {\n    P { x: 1 } == P { x: 1 }\n}\n\nfn other() -> usize {\n    7\n}\n\nfn main() -> usize with Alloc {\n    if same() { count() +% other() } else { 0 }\n}\n";
    let trait_src = "use std::cmp::{Eq, DeriveEq};\n\ntrait Gauge {\n    fn level(&self) -> Int;\n    fn doubled(&self) -> Int {\n        self.level() *% 2\n    }\n}\n\nstruct Tank {\n    v: Int,\n}\n\nimpl Gauge for Tank {\n    fn level(&self) -> Int {\n        self.v\n    }\n}\n\nstruct Pair {\n    a: Int,\n    b: Int,\n}\n\nimpl Eq for Pair = DeriveEq;\n\nstruct Other {\n    w: Int,\n}\n\nfn read<G: Gauge>(g: &G) -> Int {\n    g.level() +% g.doubled()\n}\n\nfn make() -> Tank {\n    Tank { v: 3 }\n}\n\nfn pairs() -> Bool {\n    let p = Pair { a: 1, b: 2 };\n    let q = Pair { a: 1, b: 2 };\n    p == q\n}\n\nfn other() -> Int {\n    7\n}\n\nfn main() -> Int {\n    let t = make();\n    if pairs() { read(&t) +% other() } else { 0 }\n}\n";
    let h3 = "effect P { tail op peek(x: Int) -> Int; tail op poke(x: Int) -> Int; }\nhandler H for P { tail peek(x: Int) { x +% 1 } tail poke(x: Int) { x } }\nfn use_h() -> Int { with h = H { h.peek(3) } }\nfn use_p[p: P]() -> Int { p.poke(1) }\nfn other() -> Int { 2 }\nfn main() -> Int { use_h() +% other() +% with h = H { use_p[h]() } }\n";
    let eq = BTreeSet::from([UnitName::Handler("Eq__std__cmp__P".into())]);
    let gauge = BTreeSet::from([UnitName::Handler("Gauge__Tank".into())]);
    let h = BTreeSet::from([UnitName::Handler("H".into())]);
    let cases = [
        (
            "impl.weir",
            impl_eq,
            "self.x == o.x",
            "self.x == o.x && true",
            (eq, 2),
        ),
        (
            "trait.weir",
            trait_src,
            "        self.v\n",
            "        self.v +% 1\n",
            (gauge, 2),
        ),
        (
            "trait.weir",
            trait_src,
            "self.level() *% 2",
            "self.level() *% 2 *% 2",
            (BTreeSet::from([func("Gauge__doubled")]), 1),
        ),
        ("h3.w", h3, "{ x +% 1 }", "{ let y = x; y +% 1 }", (h, 1)),
    ];
    for (name, src, from, to, want) in cases {
        let edited = src.replacen(from, to, 1);
        assert_eq!(lsp_edit(name, src, &edited, true), want, "{name}: {from}");
    }
}

/// An effect's op signature, a `canon`'s handler arguments and a clause's parameter are
/// declarations: editing one is no body edit (`memo::same_effect`, `memo::same_canon`,
/// `memo::same_handler`). The `canon` edit changes no handler: swapping its handler would mark
/// the other one canonical too.
#[test]
fn effect_canon_and_clause_parameter_edits_are_declaration_edits() {
    let effect = "effect E { tail op get() -> Int; }\nhandler H for E { tail get() { 1 } }\nfn main() -> Int { with h = H { h.get() } }\n";
    let canon = "effect Poke<Self_> { tail op poke() -> Int; }\nhandler HG<T> for Poke<Int> { tail poke() { 1 } }\ncanon Poke<Int> = HG<Int>;\nfn main() -> Int { with hc = canon Poke<Int> { hc.poke() } }\n";
    let clause = "effect P { tail op peek(x: Int) -> Int; }\nhandler H for P { tail peek(x: Int) { x } }\nfn main() -> Int { with h = H { h.peek(3) } }\n";
    for (src, from, to) in [
        (effect, "get() -> Int;", "get() -> u8;"),
        (canon, "= HG<Int>;", "= HG<Bool>;"),
        (clause, "peek(x: Int) { x }", "peek(y: Int) { y }"),
    ] {
        let edited = src.replace(from, to);
        let (a, b) = (Analysis::new("d.w", src), Analysis::new("d.w", &edited));
        let (a, b) = (a.program().expect("parses"), b.program().expect("parses"));
        assert_eq!(
            weir::check::declarations_edit(a, b),
            weir::check::DeclEdit::InPlace,
            "{edited}"
        );
    }
}

/// A `canon` line respaced moves its span while its handler is unchanged: the handler's check,
/// which reports R-Canon at the `canon`, runs again, so the diagnostic spans the line as a cold
/// check's does, and nothing else does (`memo::Changed::moved`; found by review).
#[test]
fn a_respaced_canon_rechecks_its_handler_only() {
    let src = "effect Parse<Self_> { fallible op parse(n: Int) -> Self_ row { Throw }; }\nhandler ParseBool[t: Throw] for Parse<Bool> {\n    fallible parse(n: Int) { if n == 0 { abort(0) } else { true } }\n}\ncanon Parse<Bool> = ParseBool;\nfn other() -> Int { 2 }\nfn main() -> Int { other() }\n";
    let edited = src.replace("= ParseBool;", "=   ParseBool;");
    let run = edit_cold("c.w", src, &edited).expect("same as cold");
    assert!(!run.cold_diags().is_empty(), "{edited}");
    assert_eq!(
        run.rechecked,
        BTreeSet::from([UnitName::Handler("ParseBool".into())])
    );
}

/// A `canon` that names another handler at the same length keeps every span: the change is
/// still a declaration edit (`memo::same_canon`), so the conformance of the handler it now
/// names is checked, as a cold check does, and the one it left is no longer reported.
#[test]
fn a_canon_naming_another_handler_in_place_is_checked_as_cold() {
    let src = "effect Parse<Self_> { fallible op parse(n: Int) -> Self_ row { Throw }; }\nhandler ParseBool[t: Throw] for Parse<Bool> {\n    fallible parse(n: Int) { if n == 0 { abort(0) } else { true } }\n}\nhandler ParseTrue[t: Throw] for Parse<Bool> {\n    fallible parse(n: Int) { true }\n}\ncanon Parse<Bool> = ParseBool;\nfn main() -> Int { 2 }\n";
    let edited = src.replace("= ParseBool;", "= ParseTrue;");
    let run = edit_cold("c.w", src, &edited).expect("same as cold");
    assert!(run.cold_diags().is_empty(), "{edited}");
    let run = edit_cold("c.w", &edited, src).expect("same as cold");
    assert!(!run.cold_diags().is_empty(), "{src}");
}

/// A function's `const fn` mark is part of its declaration (R-Comptime clause 9: a `const fn`
/// is a root of its package's compile-time code): marking `slash`, which runs std's unmarked
/// `is_separator`, reports what a cold check reports, and unmarking it again clears it.
#[test]
fn a_const_fn_mark_toggled_in_place_is_checked_as_cold() {
    let src = "use std::path::{is_separator};\nfn slash() -> Bool { is_separator(47u8) }\nfn main() -> Bool { slash() }\n";
    let marked = src.replace("fn slash", "const fn slash");
    let run = edit_cold("m.w", src, &marked).expect("same as cold");
    assert!(!run.cold_diags().is_empty(), "{marked}");
    let run = edit_cold("m.w", &marked, src).expect("same as cold");
    assert!(run.cold_diags().is_empty(), "{src}");
}

/// An inline hint is native code's alone: no check reads it, and it is outside its function's
/// text (its spans count from `fn`), so adding, changing or removing one on a function rechecks
/// nothing (`memo::same_fn_unit`). One on a clause moves the spans of the handler around it, as
/// any edit inside the handler does, so it rechecks the handler alone (`memo::same_handler`
/// leaves the hint out). A `const` whose evaluation reaches a hinted function, or a handler
/// whose clause's hint changes with no span moving, keeps its evaluation, so the readers of the
/// `const` are not checked again (`comptime`'s `Decl` drops the hints).
#[test]
fn an_inline_hint_edit_rechecks_nothing_it_does_not_move() {
    let src = "effect E { tail op get() -> Int; }\nhandler H for E {\n    tail get() { 1 }\n}\nfn leaf<T>(x: T) -> T { x }\nfn mid[e: E]() -> Int { leaf<Int>(e.get()) }\nfn main() -> Int { with h = H { mid[h]() } }\n";
    let always = src.replace("fn leaf", "#[inline(always)]\nfn leaf");
    let never = always.replace("inline(always)", "inline(never)");
    let mid = src.replace("fn mid", "#[inline]\nfn mid");
    for (from, to) in [
        (src, &always),
        (&always, &never),
        (&never, &src.to_string()),
        (src, &mid),
    ] {
        let run = edit_cold("hint.w", from, to).expect("same as cold");
        assert_eq!(run.rechecked, BTreeSet::new(), "{from}\n->\n{to}");
        assert!(run.reused > 0, "{to}");
    }
    let clause = src.replace("    tail get", "    #[inline(never)]\n    tail get");
    let run = edit_cold("hint.w", src, &clause).expect("same as cold");
    assert_eq!(
        run.rechecked,
        BTreeSet::from([UnitName::Handler("H".into())]),
        "{clause}"
    );
    let consts = "effect E { tail op get() -> Int; }\nhandler H for E {\n    #[inline(always)]\n    tail get() { 1 }\n}\nfn leaf<T>(x: T) -> T { x }\nconst N: Int = leaf<Int>(2);\nconst M: Int = with h = H { h.get() };\nfn n() -> Int { N }\nfn m() -> Int { M }\nfn main() -> Int { n() +% m() }\n";
    let hinted = consts.replace("fn leaf", "#[inline]\nfn leaf");
    let run = edit_cold("const.w", consts, &hinted).expect("same as cold");
    assert_eq!(run.rechecked, BTreeSet::new(), "{hinted}");
    // The same length, so no span of the handler moves: `M` keeps its evaluation, and `H`,
    // installed only by `M`'s initialiser, has no check of its own to rerun.
    let never = consts.replace("#[inline(always)]", "#[inline(never)] ");
    let run = edit_cold("const.w", consts, &never).expect("same as cold");
    assert_eq!(run.rechecked, BTreeSet::new(), "{never}");
}

/// `src`, loaded to keep its checks in `cache` (`Analysis::load_kept_in`).
fn load_kept(name: &str, src: &str, cache: &Path) -> Analysis {
    let opts = weir::surface::LoadOptions::default();
    Analysis::load_kept_in(
        name,
        src,
        &weir::package::FsLoader,
        opts,
        cache.to_path_buf(),
    )
}

/// A second load of a checked program replays the kept checks of the first (decision 15005)
/// through the cold run's rounds: the same report from as many checks, so each replayed check
/// is queued again where the cold run's was, by a summary it read (`cyc.w`), the units it reached
/// (`buf.weir`'s std callees) or the drop-glue memo it hit; a check that only hit that memo
/// (`u2`) is replayed, not run.
#[test]
fn a_kept_check_replayed_runs_the_cold_rounds() {
    let programs = [
        (
            "cyc.w",
            "effect Y { once op y() -> Unit; }\nhandler G for Y { once y() cont k { resume k(()) } }\nfn g[c: Y]() -> Unit { c.y() }\nfn k() -> Unit { () }\nfn h[c: Y]() -> Unit { c.y(); k() }\nfn f() -> Unit { with c = G { g[c](); h[c]() } }\nfn main() -> Unit { f() }\n",
        ),
        (
            "glue.w",
            "fn poke(r: &mut Int) -> Unit { *r = 9 }\nstruct S: destruct { r: &mut Int } drop { poke(self.r) }\nfn u1() -> Int { let x = 1; let s = S { r: &mut x }; destroy s; x }\nfn u2() -> Int { let y = 2; let s = S { r: &mut y }; destroy s; y }\nfn main() -> Int { u1() +% u2() }\n",
        ),
        (
            "buf.weir",
            "use std::buf::{Buf};\nuse std::cmp::{max};\n\nfn twice(x: Int) -> Int {\n    x +% x\n}\n\nfn main() -> Int with Alloc {\n    let b: Buf<u8> = Buf::new();\n    b.push(3u8);\n    max(twice(b.len().wrap::<Int>()), 1)\n}\n",
        ),
    ];
    for (name, src) in programs {
        let dir = common::Scratch::new("incr-kept-replay");
        let cold = load_kept(name, src, dir.path());
        let first = cold.report().expect("parses");
        assert!(first.diags.is_empty(), "{name}: {:?}", first.diags);
        let warm = load_kept(name, src, dir.path());
        let replayed = warm.report().expect("parses");
        let shown = Shown::of(first, cold.program().expect("parses"));
        same(&shown, replayed, warm.program().expect("parses"))
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        assert!(replayed.reused > 0, "{name}");
        assert_eq!(
            replayed.rechecked.len() + replayed.reused,
            first.rechecked.len() + first.reused,
            "{name}: {:?}",
            replayed.rechecked
        );
        assert!(!replayed.rechecked.contains(&func("u2")), "{name}");
    }
}

/// The checks a run replays from kept ones keep what they read: an edit changing whether a
/// callee may diverge (under a `limit` without `diverge`) or which calls share a frame cycle
/// (`f`'s suspending call of `h`, whose frame `al` allocates while `k` calls `f`) checks again
/// what a cold check of the edit finds changed.
#[test]
fn an_edit_after_a_replayed_kept_check_equals_a_cold_check() {
    let edits = [
        (
            "limit calm = names only {} ground {};\nfn leaf() -> Int { 1 }\nfn mid() -> Int { leaf() }\nfn f() -> Int within calm { mid() }\nfn main() -> Int { f() }\n",
            "fn leaf() -> Int { 1 }",
            "fn leaf() -> Int { loop {} }",
        ),
        (
            "effect Y { once op y() -> Unit; }\nhandler G for Y { once y() cont k { resume k(()) } }\nfn g[c: Y]() -> Unit { c.y() }\nfn k[al: Alloc]() -> Unit { loop { break }; if coin() { f[al]() } else { () }; () }\nfn h[c: Y, al: Alloc]() -> Unit { loop { break }; c.y(); if coin() { h[c, al]() } else { () }; k[al]() }\npub fn f[al: Alloc {alloc: tail}]() -> Unit { with c = G { g[c](); h[c, al]() } }\nfn main[al: Alloc]() -> Unit { f[al]() }\n",
            "if coin() { f[al]() } else { () }; ()",
            "()",
        ),
    ];
    for (src, from, to) in edits {
        let dir = common::Scratch::new("incr-kept-edit");
        let cold = load_kept("e.w", src, dir.path());
        assert!(cold.report().expect("parses").diags.is_empty(), "{src}");
        let warm = load_kept("e.w", src, dir.path());
        assert!(warm.report().expect("parses").reused > 0, "{src}");
        edit(warm, "e.w", src, &src.replace(from, to)).expect("same as cold");
    }
}
