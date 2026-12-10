// corpus.md §5.W.13 R-with-lock-callback-store-helper ❌ R-Escape: a `with_lock` callback hands `&mut w.m.r` and a borrow of a block local to a helper that stores one through the other
// `with_lock` runs the callback where it is written: its summary is applied there, and `s`, which `w.m` points to, gains `inner` (borrow-liveness monitor).
//~ ERROR R-Escape @14
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
struct W: forget { m: &mut S }
fn main[l: Lock]() -> Int {
    let outer = 0;
    let s = S { r: &outer };
    {
        let inner = 1;
        let w = W { m: &mut s };
        let m = mutex(0);
        l.with_lock(&m, |c: &mut Int| -> Unit { put(&mut w.m.r, &inner) });
        destroy m;
        ()
    };
    *s.r
}
fn put(h: &mut &Int, x: &Int) -> Unit { *h = x }
