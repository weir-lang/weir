// corpus.md §5.W.13 A-with-lock-callback-store-helper ✅ W-ClosureBorrow: a `with_lock` callback stores a borrow of a local that outlives `s` into `s` through a helper
// `s` gains `keep`, which outlives it.
//~ OUTCOME value 7
struct S: forget { r: &Int }
struct W: forget { m: &mut S }
fn main[l: Lock]() -> Int {
    let outer = 0;
    let keep = 7;
    let s = S { r: &outer };
    {
        let inner = 1;
        let w = W { m: &mut s };
        let m = mutex(0);
        l.with_lock(&m, |c: &mut Int| -> Unit { put(&mut w.m.r, &keep) });
        destroy m;
        ()
    };
    *s.r
}
fn put(h: &mut &Int, x: &Int) -> Unit { *h = x }
