use crate::package::FsLoader;
use crate::print;
use crate::surface::SRule;
use crate::{Analysis, Failure};

/// The Core W that surface program `src` elaborates to, which the checker accepts.
fn elaborate_ok(src: &str) -> String {
    let analysis = Analysis::new_surface("test.weir", src, &FsLoader);
    let prog = match analysis.program() {
        Ok(prog) => prog,
        Err(e) => panic!("elaboration failed: {e:?}"),
    };
    let printed = print::program(prog);
    let report = analysis.report().expect("elaborated");
    assert!(
        report.diags.is_empty(),
        "checker rejected elaborated program:\n{printed}\ndiags: {:?}",
        report.diags
    );
    printed
}

/// `src` elaborates to exactly one S-Unwind error, at a move of `slot`.
fn assert_unwind(src: &str, slot: &str) {
    let analysis = Analysis::new_surface("test.weir", src, &FsLoader);
    let Err(Failure::Surface(errs)) = analysis.program() else {
        panic!("expected S-Unwind");
    };
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert_eq!(errs[0].rule, SRule::Unwind);
    assert_eq!(
        errs[0].msg,
        format!("bind the call that may abort before moving `{slot}`")
    );
}

#[test]
fn reference_elaboration_1() {
    let src = r#"
struct File { fd: Int } drop { event("close") }
fn work(f: &File) -> Int with Throw { if f.fd > 1 { throw("bad") } else { f.fd } }
fn main() -> Int with Throw {
    let f = File { fd: 1 };
    let n = work(&f);
    n
}
"#;
    assert_eq!(
        elaborate_ok(src),
        r#"struct File: destruct {
    fd: Int,
} drop { event("close") }

fn work[Throw: Throw](f: &File) -> Int { if f.fd > 1 { Throw.throw("bad") } else { f.fd } }

fn main[Throw: Throw]() -> Int {
    let f = File { fd: 1 };
    let n = work[Throw](&f) on_abort {
        destroy f;
    };
    let __t1 = n;
    destroy f;
    __t1
}
"#
    );
}

#[test]
fn scope_end_and_nested_blocks() {
    let src = r#"
struct S { v: Int } drop { event("drop") }
fn main() -> Int {
    let a = S { v: 1 };
    let x = {
        let b = S { v: 2 };
        let c = S { v: 3 };
        a.v +% b.v +% c.v
    };
    x
}
"#;
    assert_eq!(
        elaborate_ok(src),
        r#"struct S: destruct {
    v: Int,
} drop { event("drop") }

fn main() -> Int {
    let a = S { v: 1 };
    let x = {
        let b = S { v: 2 };
        let c = S { v: 3 };
        let __t1 = a.v +% b.v +% c.v;
        destroy c;
        destroy b;
        __t1
    };
    let __t2 = x;
    destroy a;
    __t2
}
"#
    );
}

#[test]
fn scope_end_never_and_unit_tail() {
    let src = r#"
struct S { v: Int } drop { event("drop") }
fn unit_fn(s: S) {
    let x = S { v: 1 };
}
fn never_tail() -> Int with Throw {
    let x = S { v: 1 };
    throw("boom")
}
fn main() {
    unit_fn(S { v: 0 });
}
"#;
    assert_eq!(
        elaborate_ok(src),
        r#"struct S: destruct {
    v: Int,
} drop { event("drop") }

fn unit_fn(s: S) -> Unit {
    let x = S { v: 1 };
    destroy x;
    destroy s;
}

fn never_tail[Throw: Throw]() -> Int {
    let x = S { v: 1 };
    Throw.throw("boom") on_abort {
        destroy x;
    }
}

fn main() -> Unit {
    unit_fn(S { v: 0 });
}
"#
    );
}

#[test]
fn branch_join_if_move_in_one_branch() {
    let src = r#"
struct S { v: Int } drop { event("drop") }
fn consume(s: S) -> Int { s.v }
fn main() -> Int {
    let s = S { v: 10 };
    if coin() {
        consume(s)
    } else {
        0
    }
}
"#;
    assert_eq!(
        elaborate_ok(src),
        r#"struct S: destruct {
    v: Int,
} drop { event("drop") }

fn consume(s: S) -> Int {
    let __t1 = s.v;
    destroy s;
    __t1
}

fn main() -> Int {
    let s = S { v: 10 };
    if coin() { consume(s) } else {
        let __t1 = 0;
        destroy s;
        __t1
    }
}
"#
    );
}

#[test]
fn match_arm_binders_and_joins() {
    let src = r#"
struct S { v: Int } drop { event("drop") }
enum E { One(S), Two }
fn take(s: S) -> Int { s.v }
fn main() -> Int {
    let outer = S { v: 5 };
    let e = E::One(S { v: 1 });
    match e {
        E::One(x) => x.v +% take(outer),
        E::Two => 0,
    }
}
"#;
    assert_eq!(
        elaborate_ok(src),
        r#"struct S: destruct {
    v: Int,
} drop { event("drop") }

enum E: destruct {
    One(S),
    Two,
}

fn take(s: S) -> Int {
    let __t1 = s.v;
    destroy s;
    __t1
}

fn main() -> Int {
    let outer = S { v: 5 };
    let e = One(S { v: 1 });
    match e {
        One(x) => {
            let __t1 = x.v +% take(outer);
            destroy x;
            __t1
        },
        Two => {
            let __t2 = 0;
            destroy outer;
            __t2
        },
    }
}
"#
    );
}

#[test]
fn loop_with_break_value_and_continue() {
    let src = r#"
struct S { v: Int } drop { event("drop") }
fn main() -> Int {
    let outer = S { v: 1 };
    let res = loop {
        let inner = S { v: 2 };
        if coin() {
            continue
        } else {
            break outer.v +% inner.v
        }
    };
    res
}
"#;
    assert_eq!(
        elaborate_ok(src),
        r#"struct S: destruct {
    v: Int,
} drop { event("drop") }

fn main() -> Int {
    let outer = S { v: 1 };
    let res = loop {
        let inner = S { v: 2 };
        if coin() {
            {
                destroy inner;
                continue
            }
        } else {
            {
                let __t1 = outer.v +% inner.v;
                destroy inner;
                break __t1
            }
        }
    };
    let __t2 = res;
    destroy outer;
    __t2
}
"#
    );
}

#[test]
fn return_from_nested_blocks() {
    let src = r#"
struct S { v: Int } drop { event("drop") }
fn work(p: S) -> Int {
    let a = S { v: 1 };
    {
        let b = S { v: 2 };
        if coin() {
            return p.v +% a.v +% b.v
        } else {
            ()
        };
    };
    p.v +% a.v
}
fn main() -> Int {
    work(S { v: 0 })
}
"#;
    assert_eq!(
        elaborate_ok(src),
        r#"struct S: destruct {
    v: Int,
} drop { event("drop") }

fn work(p: S) -> Int {
    let a = S { v: 1 };
    {
        let b = S { v: 2 };
        if coin() {
            {
                let __t1 = p.v +% a.v +% b.v;
                destroy b;
                destroy a;
                destroy p;
                return __t1
            }
        } else { () };
        destroy b;
    };
    let __t2 = p.v +% a.v;
    destroy a;
    destroy p;
    __t2
}

fn main() -> Int { work(S { v: 0 }) }
"#
    );
}

#[test]
fn reassignment_and_discarded_value() {
    let src = r#"
struct S { v: Int } drop { event("drop") }
fn make(n: Int) -> S { S { v: n } }
fn main() -> Int {
    let x = make(1);
    x = make(2);
    make(3);
    x.v
}
"#;
    assert_eq!(
        elaborate_ok(src),
        r#"struct S: destruct {
    v: Int,
} drop { event("drop") }

fn make(n: Int) -> S { S { v: n } }

fn main() -> Int {
    let x = make(1);
    let __t1 = make(2);
    destroy x;
    x = __t1;
    let __t2 = make(3);
    destroy __t2;
    let __t3 = x.v;
    destroy x;
    __t3
}
"#
    );
}

#[test]
fn unwind_guard_with_inside_statement_vs_boundary() {
    let src = r#"
struct S { v: Int } drop { event("drop") }
handler Catch for Throw {
    raise fn throw(m: Str) { 0 }
}
fn may_fail() -> Int with Throw { throw("err") }
fn main() -> Int with Throw {
    let x = S { v: 1 };
    let a = with c = Catch { may_fail[c]() };
    let b = may_fail();
    x.v +% a +% b
}
"#;
    assert_eq!(
        elaborate_ok(src),
        r#"struct S: destruct {
    v: Int,
} drop { event("drop") }

handler Catch for Throw {
    raise throw(m: Str) { 0 }
}

fn may_fail[Throw: Throw]() -> Int { Throw.throw("err") }

fn main[Throw: Throw]() -> Int {
    let x = S { v: 1 };
    let a = with c = Catch { may_fail[c]() };
    let b = may_fail[Throw]() on_abort {
        destroy x;
    };
    let __t1 = x.v +% a +% b;
    destroy x;
    __t1
}
"#
    );
}

#[test]
fn callback_and_existing_user_guard() {
    let src = r#"
struct S { v: Int } drop { event("drop_s") }
struct L: linear { v: Int }
fn consume_l(l: L) { discard l }
fn run_cb(cb: fn() -> Int, no_abort_cb: fn() -> Int within edges {}) -> Int {
    let s = S { v: 1 };
    let l = L { v: 2 };
    let a = no_abort_cb();
    let b = cb() on_abort { consume_l(l) };
    consume_l(l);
    a +% b +% s.v
}
fn main() -> Int {
    run_cb(|| -> Int { 1 }, || -> Int { 2 })
}
"#;
    assert_eq!(
        elaborate_ok(src),
        r#"struct S: destruct {
    v: Int,
} drop { event("drop_s") }

struct L: linear {
    v: Int,
}

fn consume_l(l: L) -> Unit { discard l }

fn run_cb(cb: fn() -> Int, no_abort_cb: fn() -> Int within edges {}) -> Int {
    let s = S { v: 1 };
    let l = L { v: 2 };
    let a = no_abort_cb();
    let b = cb() on_abort {
        consume_l(l);
        destroy s;
    };
    consume_l(l);
    let __t1 = a +% b +% s.v;
    destroy s;
    __t1
}

fn main() -> Int { run_cb(|| -> Int { 1 }, || -> Int { 2 }) }
"#
    );
}

#[test]
fn unwind_move_into_abort_or_consumed_before_it() {
    // Moving `s` into the aborting call's own argument is allowed.
    let ok_src = r#"
struct S { v: Int } drop { event("drop") }
fn take_and_fail(s: S) -> Int with Throw { throw("err") }
fn main() -> Int with Throw {
    let s = S { v: 1 };
    take_and_fail(s)
}
"#;
    elaborate_ok(ok_src);

    // `consume(s)` has taken `s` when `fail()` aborts: nothing is left to destroy.
    let consumed_src = r#"
struct S { v: Int } drop { event("drop") }
fn consume(s: S) -> Int { s.v }
fn fail() -> Int with Throw { throw("err") }
fn main() -> Int with Throw {
    let s = S { v: 1 };
    consume(s) +% fail()
}
"#;
    elaborate_ok(consumed_src);
}

#[test]
fn closure_moves_outer_slot() {
    let src = r#"
struct S { v: Int } drop { event("drop") }
fn consume(s: S) -> Int { s.v }
fn call_it(f: fn() -> Int) -> Int { f() }
fn main() -> Int {
    let a = S { v: 1 };
    let b = S { v: 2 };
    let r = call_it(|| -> Int { a.v });
    r +% b.v
}
"#;
    let printed = elaborate_ok(src);
    assert!(printed.contains("destroy b;"));
    assert!(printed.contains("destroy a;"));

    // A closure whose body moves an outer implicit slot moves it where the closure is written,
    // so if an abort point follows in the same statement, S-Unwind is reported.
    let bad_closure = r#"
struct S { v: Int } drop { event("drop") }
fn consume(s: S) -> Int { s.v }
fn take_fn(f: fn() -> Int, x: Int) -> Int with Throw { throw("err") }
fn fail() -> Int with Throw { throw("err") }
fn main() -> Int with Throw {
    let a = S { v: 1 };
    take_fn(|| -> Int { consume(a) }, fail())
}
"#;
    assert_unwind(bad_closure, "a");
}

#[test]
fn handler_clause_finally_drop_glue_and_canonical_guard() {
    let src = r#"
struct S { v: Int } drop {
    let inner = Inner { v: 1 };
    event("drop_s")
}
struct Inner { v: Int } drop { event("drop_inner") }
#[on_abort = release_l]
struct L: linear { v: Int }
fn release_l(l: L) { discard l }
effect MyEff { fallible fn op1(x: S) -> Int; }
handler MyH for MyEff with t: Throw {
    fallible fn op1(x: S) {
        let s = S { v: 2 };
        let l = L { v: 3 };
        let r = t.throw("err") on_abort l;
        release_l(l);
        x.v +% s.v
    }
    finally[self_cap] {
        let f = S { v: 4 };
        event("fin")
    }
}
fn main() -> Int with t: Throw {
    let s = S { v: 1 };
    with h = MyH {
        h.op1(s)
    }
}
"#;
    let printed = elaborate_ok(src);
    assert!(printed.contains("destroy inner;"));
    assert!(printed.contains("destroy f;"));
    assert!(printed.contains(
        "on_abort l on_abort {\n            destroy s;\n            destroy x;\n        }"
    ));
}

/// An abort-implicit slot between two implicit ones (§9.6): one site's guard is a chain,
/// each consumer a guard of its own between the runs of destroys, so the abort consumes
/// them in reverse declaration order.
#[test]
fn canonical_guard_between_destroys() {
    let src = r#"
struct S { v: Int } drop { event("drop") }
#[on_abort = abandon]
struct W: linear { v: Int }
fn abandon(w: W) { discard w }
fn finish(w: W) -> Int { let W { v } = w; v }
fn fail(n: Int) -> Int with Throw { if n > 0 { throw("x") } else { n } }
fn main() -> Int with Throw {
    let y = S { v: 1 };
    let w = W { v: 2 };
    let z = S { v: 3 };
    let n = fail(1);
    n +% finish(w)
}
"#;
    let printed = elaborate_ok(src);
    assert!(
        printed.contains(
            "on_abort {\n        destroy z;\n    } on_abort w on_abort {\n        destroy y;\n    }"
        ),
        "{printed}"
    );
}

#[test]
fn field_projection_moves_slot() {
    let src = r#"
struct Inner { v: Int } drop { event("inner") }
struct Outer { a: Inner, b: Int }
fn consume_inner(i: Inner) -> Int { i.v }
fn main() -> Int {
    let o = Outer { a: Inner { v: 1 }, b: 2 };
    let x = o.b;
    x
}
"#;
    // Reading Copy field `o.b` does not move `o`, so `o` is destroyed at scope end.
    assert!(elaborate_ok(src).contains("destroy o;"));
}

#[test]
fn operands_bound_before_a_later_operand_aborts() {
    let src = r#"
struct S { v: Int } drop { event("drop") }
fn two_args(s: S, x: Int) -> Int { s.v +% x }
fn fail() -> Int with Throw { throw("err") }
fn main() -> Int with Throw {
    let s = S { v: 1 };
    two_args(s, fail())
}
"#;
    // §9.7: `s` is bound before `fail()` runs, which destroys it when it aborts.
    let printed = elaborate_ok(src);
    assert!(printed.contains("let __t1 = s;"), "{printed}");
    assert!(printed.contains("let __t2 = fail[Throw]() on_abort {\n            destroy __t1;"));
    assert!(printed.contains("two_args(__t1, __t2)"));
}
