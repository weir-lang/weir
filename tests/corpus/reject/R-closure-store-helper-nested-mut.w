// corpus.md §5.K.7 R-closure-store-helper-nested-mut ❌ R-Escape: a closure hands `&mut w.m.r` and a borrow of a block local to a helper that stores one through the other
// `put` may store `&inner` into `*w.m`, which is `s`: the store is in `f`'s summary, so at `f()` `s` gains `inner` and outlives it (borrow-liveness monitor). The `&mut` argument may point at several captures here; only its own place, which no other argument hands, is left out of what the callee may store through it (decision 676).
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
        let f = || -> Unit { put(&mut w.m.r, &inner) };
        f();
        ()
    };
    *s.r
}
fn put(h: &mut &Int, x: &Int) -> Unit { *h = x }
