// corpus.md §5.K.203 A-frozen-handle-held-mut-read-through-handle ✅ value 1: a local written, then lent `&mut` into an `Rc`'s payload and read through the handle; a walk that enters a handle from no frozen zone carries no stamp
// `*b.r` is no use of a shared borrow: its walk enters the `Rc` from `Zone::OPEN`, so `Freeze::Handle` carries nothing (`Freeze::carried`), and the `&mut n` it meets leads back into no frozen zone (decision 6701), whatever was written to `n` before. Kills `Freeze::carried` returning `Some(0)`, under which the walk resumed a zone frozen at stamp 0 and `n = 1` read as a write after it (decision 6702).
//~ OUTCOME value 1
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    n = 1;
    let b = rc[al](S2 { r: &mut n });
    let x = *b.r;
    destroy b;
    x
}
