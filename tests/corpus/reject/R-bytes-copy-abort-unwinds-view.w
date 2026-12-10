// corpus.md §5.Z.2 R-bytes-copy-abort-unwinds-view ❌ R-Escape: an outer local holding a view of a `Bytes[n]` local is judged where an abort unwinds the buffer, as a borrow of any `copy` local is: a `copy` local is never moved out, so no later use finds it gone (decision 4865, which moved this report from the read of `r` to its store)
// `r` views `b` when `c.boom()` unwinds `b`'s block; the other path points `r` back at `o` first. Unchecked, on the path that aborts, the read after the `with` finds `b`'s bytes ended. The same store with `r` never read again was accepted before decision 4865 and is rejected with it, as for an `Int` local.
//~ ERROR R-Escape @12
//~ UNCHECKED violation borrow-liveness
effect Ex { raise op boom() -> !; }
handler Catch for Ex { raise boom() { 7 } }
fn main[p: Panic]() -> Int {
    let o: Bytes[4] = bytes_new(4);
    let r = slice[p](&o, 0, 2);
    let n = with c = Catch {
        let b: Bytes[4] = bytes_new(4);
        r = slice[p](&b, 0, 2);
        if coin() { c.boom() } else { () };
        r = slice[p](&o, 0, 2);
        1
    };
    n +% from<u8, Int>(byte_at[p](r, 0))
}
