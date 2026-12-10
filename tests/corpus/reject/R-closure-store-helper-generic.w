// corpus.md §5.K.7 R-closure-store-helper-generic ❌ R-Escape: R-closure-store-helper-nested-mut through a generic helper
// `put<&Int>` stores `&inner` into `s` through `w.m` as the non-generic helper does (borrow-liveness monitor).
//~ ERROR R-Escape @13
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
struct W: forget { m: &mut S }
fn main() -> Int {
    let outer = 0;
    let s = S { r: &outer };
    {
        let inner = 1;
        let w = W { m: &mut s };
        let f = || -> Unit { put<&Int>(&mut w.m.r, &inner) };
        f();
        ()
    };
    *s.r
}
fn put<T: copy>(h: &mut T, x: T) -> Unit { *h = x }
