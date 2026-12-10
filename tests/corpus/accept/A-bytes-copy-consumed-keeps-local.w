// corpus.md §5.Z.1 A-bytes-copy-consumed-keeps-local ✅ W-Move: `forget` and `destroy` of a `Bytes[n]` local consume a copy of it (W-Move clause 1): the local keeps its bytes and a view of it stays live (decisions 124, 4865)
// `r` views `b`; after `forget b` and `destroy b` both read byte 1. Value `3 + 3` → 6. R-forget-bytes-slice-stale is the twin whose bytes sit in a struct that is not `copy`.
//~ OUTCOME value 6
fn main[p: Panic]() -> Int {
    let b: Bytes[4] = bytes_new(4);
    byte_set(&mut b, 1usize, 3u8);
    let r = slice[p](&b, 0, 4);
    forget b;
    destroy b;
    from<u8, Int>(byte_at[p](r, 1)) +% from<u8, Int>(byte_at(&b, 1usize))
}
