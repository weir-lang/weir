// corpus.md §5.S.2 A-handle-mut-copy-out-shared-mutex-borrow ✅ value 5: an `&Mutex[S2]` copied out of an `Rc` payload and locked; the callback writes through the payload's `&mut` (HuntK PREC-1, P16)
// A shared borrow of a `Mutex` is no exclusive `&mut`, and `with_lock`'s callback reaches the payload exclusively (fb60f3496). Rejected before fb60f3496 (precision).
//~ OUTCOME value 5
struct S2: forget { r: &mut Int }
struct H: forget { m: &Mutex[S2] }
fn main[al: Alloc, l: Lock]() -> Int { let n = 0; let mx = mutex(S2 { r: &mut n }); let b = rc[al](H { m: &mx }); let y = (*b).m; let v = l.with_lock(y, |p: &mut S2| -> Int { *(*p).r = 5; *(*p).r }); destroy b; destroy mx; v }
