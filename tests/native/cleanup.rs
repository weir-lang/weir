//! Code lowered away from where it is written: an `on_abort` guard at each abort that crosses
//! it, what an exit leaves on its way out, and a `drop` block's fields at its end. Each program
//! is built at -O0 and -O2 against the interpreter, its trace and its heap's frees compared.

use super::{all_in_slice, emit_ir};

const PRE: &str = r#"
effect T { raise op r() -> !; tail op t(n: Int) -> Int; }
handler H for T { raise r() { () } tail t(n: Int) { n } }
handler G(k: Int) for T { raise r() { () } tail t(n: Int) { n +% self.k } }
effect Tag<X> { tail op tag(x: &X) -> Str; }
handler Outer for Tag<Int> { tail tag(x: &Int) { "outer tag" } }
handler TagH for Tag<Int> { tail tag(x: &Int) { "inner tag" } }
struct L: destruct { n: Str } drop { event(self.n) }
struct Q: forget copy { x: Int }
enum Color: forget copy { Red, Blue }
struct Two: destruct { p: L, q: L }
#[on_abort = roll]
struct Tx: linear { s: Str }
fn roll[g: Tag<Int>](t: Tx) -> Unit { let n = 0; event(t.s); event(g.tag(&n)); discard t }
handler Bk[up: Alloc](n: Str) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event(self.n); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
"#;

/// `PRE` with each of `cases`, whole programs, run by `all_in_slice`.
fn run(cases: &[(&str, &str)]) {
    let srcs: Vec<(&str, String)> = (cases.iter())
        .map(|(l, s)| (*l, format!("{PRE}{s}")))
        .collect();
    let srcs: Vec<(&str, &str)> = srcs.iter().map(|(l, s)| (*l, s.as_str())).collect();
    all_in_slice(&srcs);
}

/// A guard's names mean what they mean where it is written, whatever the guarded expression
/// binds around the abort: a `let`, a loop's or `match`'s binder, a capability, a field binder.
#[test]
fn guard_reads_its_own_scope() {
    run(&[
        (
            "let",
            "fn main() -> Int { let x = 1; let o = 0; with h = H { { let x = 2; h.r() } on_abort { o = x } }; o }",
        ),
        (
            "let-of-another-type",
            r#"fn main() -> Int { let x = 1; let o = 0; with h = H { { let x = "s"; event(x); h.r() } on_abort { o = x } }; o }"#,
        ),
        (
            "for-binder",
            "fn main() -> Int { let x = 1; let o = 0; with h = H { { for x in 5..6 { h.r() } } on_abort { o = x } }; o }",
        ),
        (
            "match-binder",
            "fn main() -> Int { let x = 1; let o = 0; with h = H { { match Some<Int>(9) { Some(x) => h.r(), None => () } } on_abort { o = x } }; o }",
        ),
        (
            "box-freed-once",
            "fn main[a: Alloc]() -> Int { with h = H { let x = new[a] (1); { let x = new[a] (2); h.r() on_abort { destroy x } } on_abort { destroy x }; destroy x }; 1 }",
        ),
        (
            "tracked-arena",
            r#"fn main[al: Alloc]() -> Int {
                with h = H { let a: Tracked[L] = tracked_arena[al](); let r = alloc_ref(a, L { n: "outer" });
                    { let a: Tracked[L] = tracked_arena[al](); let s = alloc_ref(a, L { n: "inner" }); h.r() on_abort { destroy a } } on_abort { destroy a };
                    destroy a };
                1 }"#,
        ),
        (
            "capability",
            "fn main() -> Int { let o = 0; with a = H { with c = G(1) { { with c = G(100) { a.r() } } on_abort { o = c.t(0) } } }; o }",
        ),
        (
            "nested-guards",
            "fn main() -> Int { let x = 1; let o = 0; with h = H { { let x = 3; { let x = 4; h.r() } on_abort { o = o *% 10 +% x } } on_abort { o = o *% 10 +% x } }; o }",
        ),
        // The guarded path that did not abort goes on with the bindings it had.
        (
            "after-the-guard",
            "fn main() -> Int { let x = 1; let o = 0; with h = H { { let x = 2; (if coin() { h.r() } else { () }) on_abort { o = x }; o = x +% 10; let y = x; o = o +% y } on_abort { o = o *% 10 +% x } }; o }",
        ),
    ]);
}

/// The canonical guard of `x` consumes the `x` of its scope, with the capability its consumer
/// takes there: the installed `Tag<Int>`, not the one the guarded expression's `canon` binds.
/// Its consumer's regions are bound as a call's are, so a box the consumer destroys is freed.
#[test]
fn canonical_guard_is_a_call_in_its_own_scope() {
    run(&[
        (
            "canonical-frees",
            r#"#[on_abort = rb]
            struct Tb: linear { n: Box[home] L }
            fn rb[f: Free](t: Tb[_]) -> Unit { match t { Tb(n) => { destroy[f] n } } }
            fn go[al: Alloc, h: T]() -> Unit { let b = Tb { n: new[al] L { n: "boxed" } }; { if coin() { h.r() } else { () } } on_abort b; rb[al](b) }
            fn main[al: Alloc]() -> Int { with h = H { go[al, h]() }; 1 }"#,
        ),
        (
            "canonical",
            r#"canon Tag<Int> = TagH;
        fn main() -> Int { with g = Outer { with a = H { let x = Tx { s: "outer" };
            { let x = Tx { s: "inner" }; with k = canon Tag<Int> { a.r() } on_abort x } on_abort x } }; 1 }"#,
        ),
    ]);
}

/// A guard names its own variant where the guarded expression loops over another type's by the
/// same name.
#[test]
fn guard_reads_its_own_variant_binder() {
    run(&[(
        "variant-binder",
        r#"fn each<A: reflect, B: reflect>[h: T]() -> Unit {
            comptime for v in variants<A>() {
                { comptime for v in variants<B>() { h.r() } } on_abort { event(v.name) }
            }
        }
        fn main() -> Int { with h = H { each<Color, Q>[h]() }; 1 }"#,
    )]);
}

/// An unwind and an exit run what they cross innermost first: an arena bound inside a guarded
/// expression goes back before the guard runs, an evaluated operand's between the guards around
/// it, and one bound in a reflected literal's field before the fields evaluated. So does the
/// cancel of a suspended body, whose guards run in its frame.
#[test]
fn unwind_leaves_scopes_innermost_first() {
    run(&[
        (
            "suspended",
            r#"effect Y { once op y(n: Int) -> Int; }
            handler Can[al: Alloc] for Y { once y(n: Int) cont k { if n == 0 { cancel k; 90 } else { let r = resume k(n); event("after"); r } } }
            fn deep[y: Y, bk: Alloc](p: Int) -> Int {
                let x = L { n: "outer" };
                let v = {
                    let x = arena[bk](); let q = alloc_ref(x, Q { x: 1 });
                    { let x = L { n: "inner" }; let r = y.y(p) on_abort { destroy x }; destroy x; r }
                } on_abort { event("guard"); destroy x };
                destroy x; v }
            fn main[al: Alloc]() -> Int { with bk = Bk[al]("free") { with c = Can[al] { deep[c, bk](1) +% deep[c, bk](0) } } }"#,
        ),
        (
            "literal-field",
            r#"effect Mk<X> { tail op mk() -> X; }
            handler MkL for Mk<L> { tail mk() { L { n: "field" } } }
            canon Mk<L> = MkL;
            fn build<A: reflect struct(Mk)>[bk: Alloc](stop: Bool) -> Option<A> {
                Some<A>(A { [f]: {
                    let s = arena[bk](); let q = alloc_ref(s, Q { x: 1 });
                    if stop { if f.index == 1usize { return None<A> } else { () } } else { () };
                    with h = canon Mk<f> { h.mk() } } }) }
            fn main[al: Alloc]() -> Int { with bk = Bk[al]("free") { match build<Two>[bk](coin()) { Some(t) => { destroy t; 1 }, None => 0 } } }"#,
        ),
        (
            "arena-then-guard",
            r#"fn main[al: Alloc]() -> Int { with bk = Bk[al]("free") { with h = H {
                { let s = arena[bk](); let q = alloc_ref(s, Q { x: 1 }); h.r() } on_abort { event("guard") } } }; 1 }"#,
        ),
        (
            "guard-between-arenas",
            r#"fn two(a: Arena, u: Unit) -> Unit { () }
            fn main[al: Alloc]() -> Int { with b1 = Bk[al]("bound") { with b2 = Bk[al]("operand") { with h = H {
                let s = arena[b1](); let q = alloc_ref(s, Q { x: 1 });
                let t = arena[b2](); let p = alloc_ref(t, Q { x: 1 });
                two(t, h.r() on_abort { event("inner") }) on_abort { event("outer") } } } }; 1 }"#,
        ),
    ]);
}

/// A field a `drop` block moves on some paths runs its own glue on the others, by whatever the
/// paths part: a branch, a `return`, a loop, a `with` body, a guard; and one it stores again is
/// destroyed after the block.
#[test]
fn drop_block_moves_a_field_by_path() {
    run(&[
        (
            "branch",
            r#"struct S: destruct { a: L } drop { if coin() { let x = self.a; destroy x } else { () } }
            fn main() -> Int { let s = S { a: L { n: "a" } }; destroy s; 1 }"#,
        ),
        (
            "return",
            r#"struct S: destruct { early: Bool, a: L } drop { if self.early { return } else { () }; let x = self.a; destroy x; event("taken") }
            fn main() -> Int { let s = S { early: coin(), a: L { n: "a" } }; destroy s; 1 }"#,
        ),
        (
            "box",
            r#"struct S: destruct { keep: Bool, b: Box[home] Int } drop[f: Free[home]] { if self.keep { return } else { () }; let b = self.b; destroy[f] b }
            fn main[al: Alloc]() -> Int { for i in 0..10 { let s = S { keep: i < 5, b: new[al] (i) }; destroy s }; 1 }"#,
        ),
        (
            "stored-again",
            r#"struct S: destruct { a: L } drop { let x = self.a; self.a = L { n: "new" }; destroy x }
            fn main() -> Int { let s = S { a: L { n: "old" } }; destroy s; 1 }"#,
        ),
        (
            "stored-again-on-a-path",
            r#"struct S: destruct { a: L, b: L } drop { let x = self.a; if coin() { self.a = L { n: "new" } } else { () }; destroy x }
            fn main() -> Int { let s = S { a: L { n: "old" }, b: L { n: "b" } }; destroy s; 1 }"#,
        ),
        (
            "loop",
            r#"struct S: destruct { a: L } drop { for i in 0..3 { if i == 1 { let x = self.a; destroy x; return } else { () }; if coin() { return } else { () } } }
            fn main() -> Int { let s = S { a: L { n: "a" } }; destroy s; 1 }"#,
        ),
        (
            "with-body",
            r#"struct S: destruct { a: L, b: L, c: L } drop {
                with h = H { if coin() { let x = self.a; destroy x; h.r() } else { () } };
                with h = H { let y = self.b; destroy y; if coin() { h.r() } else { () } };
                with h = H { with k = H { if coin() { let z = self.c; destroy z; k.r() } else { h.r() } } };
                event("end") }
            fn main() -> Int { let s = S { a: L { n: "a" }, b: L { n: "b" }, c: L { n: "c" } }; destroy s; 1 }"#,
        ),
        (
            "with-body-stores-again",
            r#"struct S: destruct { a: L } drop { let x = self.a; with h = H { if coin() { self.a = L { n: "new" }; h.r() } else { () } }; destroy x }
            fn main() -> Int { let s = S { a: L { n: "old" } }; destroy s; 1 }"#,
        ),
        (
            "guard",
            r#"struct S: destruct { a: L } drop { with h = H { (if coin() { h.r() } else { () }) on_abort { let x = self.a; destroy x; event("guard") } }; event("end") }
            fn main() -> Int { let s = S { a: L { n: "a" } }; destroy s; 1 }"#,
        ),
        (
            "fields-of-the-field",
            r#"struct S: destruct { t: Two } drop { if coin() { match self.t { Two(p, q) => { destroy q; destroy p } } } else { () } }
            fn main() -> Int { let s = S { t: Two { p: L { n: "p" }, q: L { n: "q" } } }; destroy s; 1 }"#,
        ),
    ]);
}

/// Where every path agrees, moved or not, the glue has no flag: it tests nothing and stores no
/// `Bool`.
#[test]
fn field_moved_on_every_path_has_no_flag() {
    let glue = |body: &str| {
        let ir = emit_ir(&format!(
            "{PRE}struct S: destruct {{ a: L }} drop {{ {body} }}
            fn main() -> Int {{ let s = S {{ a: L {{ n: \"a\" }} }}; destroy s; 1 }}"
        ));
        (ir.split("\ndefine "))
            .find(|f| f.lines().next().is_some_and(|l| l.contains("@w.drop_S.")))
            .unwrap_or_else(|| panic!("no glue of `S` in the IR:\n{ir}"))
            .to_string()
    };
    for body in [
        r#"event("held")"#,
        "let x = self.a; destroy x",
        r#"let x = self.a; self.a = L { n: "new" }; destroy x"#,
        "with h = H { let x = self.a; destroy x }",
    ] {
        let f = glue(body);
        assert!(!f.contains("store i8 1"), "a flag for `{body}`:\n{f}");
    }
    let f = glue("if coin() { let x = self.a; destroy x } else { () }");
    assert!(f.contains("store i8 1"), "no flag:\n{f}");
}
