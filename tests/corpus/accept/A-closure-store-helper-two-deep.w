// corpus.md §5.W.13 A-closure-store-helper-two-deep ✅ W-ClosureBorrow: A-closure-store-helper-nested-mut two `&mut` deep
// A value read out of the capture `v` may be stored into `s`; at `f()` `s` takes of it only what its type can borrow: `keep` and `outer`, not `w`.
//~ OUTCOME value 7
struct S: forget { r: &Int }
struct W: forget { m: &mut S }
struct V: forget { n: &mut W }
fn main() -> Int {
    let outer = 0;
    let keep = 7;
    let s = S { r: &outer };
    {
        let inner = 1;
        let w = W { m: &mut s };
        let v = V { n: &mut w };
        let f = || -> Unit { put(&mut v.n.m.r, &keep) };
        f();
        ()
    };
    *s.r
}
fn put(h: &mut &Int, x: &Int) -> Unit { *h = x }
