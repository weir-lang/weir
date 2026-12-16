// corpus.md §5.Z.1 A-bytes-panic-cap ✅ R-PanicSite

// A read that can panic takes the `Panic` capability. The buffer is zeroed, so the read in range is `0`.
//~ OUTCOME value 1
fn main[p: Panic]() -> Int {
    let b: Array[2] u8 = array_repeat(0u8, 2);
    if byte_at[p](array_view(&b), 1) == 0u8 { 1 } else { 0 }
}
