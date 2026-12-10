// corpus.md §5.S.2 R-escape-self-loan-nested-field-store ❌ R-Escape: a self-loan at depth 2 (`s.i.b = &s.i.a`) moved by a store into another struct's field (decision 10790)
// `s.i.b` is every part of `S` able to hold a borrow, so the store replaces what `s` holds, the loan of `s.i.a` keeping `s` among it (R-Store clause 1); `w.w = s` moves `s`, and `*w.w.i.b` uses `w`, which now depends on it (R-Escape clause 9). Rust refuses the move (E0505). Unchecked, object-liveness reports the read.
//~ ERROR R-Escape @15
//~ UNCHECKED violation object-liveness
struct I: forget { a: Int, b: &Int }
struct S: forget { i: I }
struct W: forget { w: S }
fn main() -> Int {
    let x = 0;
    let o = S { i: I { a: 1, b: &x } };
    let s = S { i: I { a: 41, b: &x } };
    s.i.b = &s.i.a;
    let w = W { w: o };
    w.w = s;
    *w.w.i.b
}
