// corpus.md §5.K.7 R-closure-store-helper-two-deep ❌ R-Escape: R-closure-store-helper-nested-mut two `&mut` deep
// `put` stores `&inner` into `s`, reached from the capture `v` through `v.n` and then `.m` (borrow-liveness monitor).
//~ ERROR R-Escape @15
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
struct W: forget { m: &mut S }
struct V: forget { n: &mut W }
fn main() -> Int {
    let outer = 0;
    let s = S { r: &outer };
    {
        let inner = 1;
        let w = W { m: &mut s };
        let v = V { n: &mut w };
        let f = || -> Unit { put(&mut v.n.m.r, &inner) };
        f();
        ()
    };
    *s.r
}
fn put(h: &mut &Int, x: &Int) -> Unit { *h = x }
