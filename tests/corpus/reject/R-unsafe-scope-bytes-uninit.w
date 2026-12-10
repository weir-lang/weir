// corpus.md §5.W.2 R-unsafe-scope-bytes-uninit ❌ R-UnsafeScope

// `ptr_ref` outside `unsafe` of a `Bytes[2]` slot never written: rejected as R-UnsafeScope; run unchecked, the byte read through the borrow fires the `raw` monitor, as a field read through it does (it fired object-liveness, so the same read inside `unsafe`, where an uninitialised slot is the code's obligation, looked like a checker bug).
//~ ERROR R-UnsafeScope @8
//~ UNCHECKED violation raw
fn main[al: Alloc, pn: Panic]() -> u8 {
    let p = alloc_raw<Bytes[2]>[al](1usize);
    byte_at[pn](ptr_ref(p), 1usize)
}
