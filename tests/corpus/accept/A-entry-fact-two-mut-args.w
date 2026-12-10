// corpus.md §5.W.3 A-entry-fact-two-mut-args ✅ R-EntryFact, R-OverflowFact: a call's entry facts are judged where its arguments begin, so another `&mut` argument beside the one a fact names, in either order and beside a value, leaves the fact standing (decision 8781)
// Evaluating `&mut v, &mut s` writes nothing, so nothing writes through `&mut v` before `f` starts and `4 <= v.n` from the `if` holds at entry, though lending `v` beside another writer unsettles it for the rest of the path (R-OverflowFact clause 10). Value 13: `f` returns 5, `g` returns 6, `s.n` is 2.
//~ OUTCOME value 13
struct S: forget { n: Int }
fn f(v: &mut S, s: &mut S) -> Int requires v.n >= 4 {
    s.n = v.n;
    v.n = 0;
    s.n
}
fn g(s: &mut S, i: Int, v: &mut S) -> Int requires i < v.n {
    s.n = i;
    v.n
}
fn main() -> Int {
    let v = S { n: 5 };
    let s = S { n: 0 };
    let a = if 4 <= v.n { f(&mut v, &mut s) } else { 0 };
    let w = S { n: 6 };
    let b = if 2 < w.n { g(&mut s, 2, &mut w) } else { 0 };
    a +% b +% s.n
}
//| struct S { n: Int }
//| fn f(v: &mut S, s: &mut S) -> Int requires v.n >= 4 {
//|     s.n = v.n;
//|     v.n = 0;
//|     s.n
//| }
//| fn g(s: &mut S, i: Int, v: &mut S) -> Int requires i < v.n {
//|     s.n = i;
//|     v.n
//| }
//| fn main() -> Int {
//|     let v = S { n: 5 };
//|     let s = S { n: 0 };
//|     let a = if 4 <= v.n { f(&mut v, &mut s) } else { 0 };
//|     let w = S { n: 6 };
//|     let b = if 2 < w.n { g(&mut s, 2, &mut w) } else { 0 };
//|     a +% b +% s.n
//| }
