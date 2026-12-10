// corpus.md §5.W.13 A-closure-store-helper-nested-mut ✅ W-ClosureBorrow: a closure stores a borrow of a local that outlives `s` into `s` through a helper and `w.m`
// At `f()` `s` gains `keep`, which outlives it; `s` gains nothing of `w` or `inner`, which its type cannot borrow.
//~ OUTCOME value 7
struct S: forget { r: &Int }
struct W: forget { m: &mut S }
fn main() -> Int {
    let outer = 0;
    let keep = 7;
    let s = S { r: &outer };
    {
        let inner = 1;
        let w = W { m: &mut s };
        let f = || -> Unit { put(&mut w.m.r, &keep) };
        f();
        ()
    };
    *s.r
}
fn put(h: &mut &Int, x: &Int) -> Unit { *h = x }
