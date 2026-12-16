// corpus.md §5.Z.1 A-bytes-copy-consumed-keeps-local ✅ W-Move: `forget` and `destroy` of a `Array[n] u8` local consume a copy of it (W-Move clause 1): the local keeps its bytes and a view of it stays live (decisions 124, 4865)
// `r` views `b`; after `forget b` and `destroy b` both read byte 1. Value `3 + 3` → 6. R-forget-bytes-slice-stale is the twin whose bytes sit in a struct that is not `copy`.
//~ OUTCOME value 6
fn main[p: Panic]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    byte_set(array_view_mut(&mut b), 1usize, 3u8);
    let r = slice[p](array_view(&b), 0, 4);
    forget b;
    destroy b;
    from<u8, Int>(byte_at[p](r, 1)) +% from<u8, Int>(byte_at(array_view(&b), 1usize))
}
