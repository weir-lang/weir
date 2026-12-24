//! An owner a struct, an enum's payload or an array holds is released where the holder is
//! dropped (R-Owner clause 13), as the interpreter releases it: its backing's `free` traced, in
//! declaration order inside a holder, and no block left.

use super::{Bin, Device, O2, all_in_slice};

const PRE: &str = r#"handler Bk[up: Alloc](n: Str) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event(self.n); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Ex { raise op boom() -> !; }
handler Catch for Ex { raise boom() { 7 } }
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
struct Own: forget { a: Arena, h: Option<Ref[home] Q> }
struct Nest: forget { o: Op, p: Option<Op>, m: Mutex[Arena] }
struct Lin: linear { a: Arena }
enum En: forget { One(Int, Arena), Pair(Arena, Arena), Zero }
effect E { tail op e() -> Int; }
handler K(o: Op) for E { tail e() { self.o.n } }
handler KF(o: Op) for E { tail e() { self.o.n } finally { if coin() { let x = self.o; event("moved") } else { event("kept") } } }
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
fn eat(o: Op) -> Int { o.n }
fn early(o: Op) -> Int { if coin() { return 1 } else { () }; 2 }
fn two(o: Op, n: Int) -> Int { event("two"); n }
fn gen<X: forget>(x: X) -> Int { destroy x; 1 }
fn ident<X>(x: X) -> X { x }
"#;

/// Each shape's statements over the backings `p` and `q`, and what the default path traces.
const SHAPES: &[(&str, &str, &str)] = &[
    ("struct", "let o = Op { a: mk[p](), n: 1 }; o.n", "p"),
    (
        "owned",
        "let s = mk[p](); let c = alloc_ref(s, Q { x: 1 }); let o = Own { a: s, h: None<Ref[s] Q> }; 1",
        "p",
    ),
    (
        "nest",
        "let o = Nest { o: Op { a: mk[p](), n: 1 }, p: Some<Op>(Op { a: mk[q](), n: 2 }), m: mutex(mk[p]()) }; o.o.n",
        "p, q, p",
    ),
    (
        "enum",
        "let o = if coin() { One(1, mk[p]()) } else { if coin() { Pair(mk[p](), mk[q]()) } else { Zero } }; 1",
        "",
    ),
    (
        "array",
        "let o = [Op { a: mk[p](), n: 1 }, Op { a: mk[q](), n: 2 }]; 1",
        "p, q",
    ),
    (
        "array-of-arenas",
        "let o = [mk[p](), mk[q](), mk[p]()]; 1",
        "p, q, p",
    ),
    (
        "option",
        "let o = if coin() { Some<Arena>(mk[p]()) } else { None<Arena> }; 1",
        "",
    ),
    ("param", "eat(Op { a: mk[p](), n: 4 })", "p"),
    ("param-return", "early(Op { a: mk[p](), n: 4 })", "p"),
    (
        "operand-abort",
        "with c = Catch { two(Op { a: mk[p](), n: 1 }, c.boom()) }",
        "p",
    ),
    (
        "local-abort",
        r#"with c = Catch { let o = Op { a: mk[p](), n: 1 }; let r = Op { a: mk[q](), n: 1 }; if coin() { c.boom() } else { () }; event("end"); 1 }"#,
        "end, q, p",
    ),
    (
        "statement",
        r#"Op { a: mk[p](), n: 1 }; event("after"); 1"#,
        "p, after",
    ),
    (
        "loop-value",
        "let i = 0; loop { if i == 2 { break 5 } else { () }; i = i +% 1; Op { a: mk[p](), n: 1 } }",
        "p, p",
    ),
    (
        "loop-local",
        r#"for i in 0..3 { let o = Op { a: mk[p](), n: i }; if i == 1 { break } else { event("go") } }; 1"#,
        "go, p, p",
    ),
    (
        "assign",
        r#"let o = Op { a: mk[p](), n: 1 }; o = Op { a: mk[q](), n: 2 }; event("assigned"); o.n"#,
        "p, assigned, q",
    ),
    (
        "assign-field",
        r#"let o = Op { a: mk[p](), n: 1 }; o.a = mk[q](); event("assigned"); o.n"#,
        "p, assigned, q",
    ),
    (
        "moved",
        r#"let o = Op { a: mk[p](), n: 1 }; let r = o; event("moved"); r.n"#,
        "moved, p",
    ),
    (
        "moved-on-a-path",
        r#"let o = Op { a: mk[p](), n: 1 }; if coin() { let r = o; event("moved") } else { () }; event("end"); 1"#,
        "end, p",
    ),
    (
        "destroyed",
        r#"let o = Op { a: mk[p](), n: 1 }; destroy o; event("destroyed"); 1"#,
        "p, destroyed",
    ),
    (
        "destroyed-on-a-path",
        r#"let o = [mk[p](), mk[q]()]; if coin() { destroy o } else { () }; event("end"); 1"#,
        "end, p, q",
    ),
    (
        "forgotten",
        r#"let o = Op { a: mk[p](), n: 1 }; forget o; event("forgotten"); 1"#,
        "forgotten",
    ),
    (
        "projected",
        "Nest { o: Op { a: mk[p](), n: 3 }, p: Some<Op>(Op { a: mk[q](), n: 2 }), m: mutex(mk[p]()) }.o.n",
        "q, p, p",
    ),
    (
        "match-wild",
        r#"match One(1, mk[p]()) { One(n, _) => { event("arm"); n }, Pair(_, _) => 2, Zero => 3 }"#,
        "p, arm",
    ),
    (
        "match-bind",
        r#"match Pair(mk[p](), mk[q]()) { One(n, a) => n, Pair(a, b) => { event("arm"); 2 }, Zero => 3 }"#,
        "arm, q, p",
    ),
    (
        "match-struct",
        r#"let o = Op { a: mk[p](), n: 1 }; match o { Op(a, n) => { event("arm"); n } }"#,
        "arm, p",
    ),
    (
        "state",
        r#"let r = with k = K(Op { a: mk[p](), n: 1 }) { k.e() }; event("out"); r"#,
        "p, out",
    ),
    (
        "state-finally",
        r#"let r = with k = KF(Op { a: mk[p](), n: 1 }) { k.e() }; event("out"); r"#,
        "kept, p, out",
    ),
    ("generic", "gen<Op>(Op { a: mk[p](), n: 1 })", "p"),
    (
        "generic-result",
        "ident<Op>(Op { a: mk[p](), n: 1 }).n",
        "p",
    ),
    (
        "replaced",
        r#"let o = Op { a: mk[p](), n: 1 }; replace(&mut o, Op { a: mk[q](), n: 2 }); event("replaced"); o.n"#,
        "p, replaced, q",
    ),
    (
        "boxed",
        r#"let b = new[al] Op { a: mk[p](), n: 1 }; destroy b; event("end"); 1"#,
        "p, q, end",
    ),
    (
        "uninit",
        "let o: Op = uninit; o.a = mk[p](); if coin() { o.n = 1 } else { o.n = 2 }; o.n",
        "p",
    ),
    (
        "uninit-part",
        r#"let o: Op = uninit; o.a = mk[p](); event("part"); 1"#,
        "part, p",
    ),
    (
        "closure",
        "let o = Op { a: mk[p](), n: 1 }; let f = || -> Int { o.n }; f()",
        "p",
    ),
    (
        "linear",
        r#"let o = Lin { a: mk[p]() }; discard o; event("end"); 1"#,
        "end",
    ),
];

#[test]
fn held_owners_are_released_as_interpreted() {
    let cases: Vec<(&str, String)> = (SHAPES.iter())
        .map(|&(label, body, _)| {
            let main = format!(
                "fn main[al: Alloc]() -> Int {{ with p = Bk[al](\"p\") {{ with q = Bk[al](\"q\") {{ {body} }} }} }}"
            );
            (label, format!("{PRE}{main}"))
        })
        .collect();
    let cases: Vec<(&str, &str)> = cases.iter().map(|(l, s)| (*l, s.as_str())).collect();
    for (inside, (label, _, trace)) in all_in_slice(&cases).iter().zip(SHAPES) {
        let out = Bin::compile(&inside.ir, O2).run(Device::Sim, &[]);
        let got = String::from_utf8_lossy(&out.stdout);
        assert_eq!(
            got.split("trace: ").nth(1),
            Some(&*format!("{trace}\n")),
            "{label}"
        );
    }
}
