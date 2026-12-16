// corpus.md §5.K.42 R-region-released-field-bytes ❌ R-Escape: a `slice` of a field of an arena object escapes the block whose arena is released; unchecked, the field's storage was freed with the region
// Decision 569: a released region's objects free their contents, and an inline field left a tombstone ended by region liveness; the view reaches the field's byte array directly, so that tombstone, not the region's own state, reports it.
//~ ERROR R-Escape @10
//~ UNCHECKED violation region-liveness
struct Big: forget { b: Array[4] u8 }
fn main[al: Alloc, p: Panic]() -> Int {
    let s = {
        let a = arena[al]();
        let r = alloc_ref(a, Big { b: array_repeat(0u8, 4) });
        slice[p](array_view(&r.b), 0, 4)
    };
    from<u8, Int>(byte_at[p](s, 0))
}
