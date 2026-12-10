// corpus.md §5.W.2 R-unsafe-opaque-cont ❌ R-UnsafeOpaque, R-Linear

// A raw pointer to a `Cont` is rejected: its pointee must be plain data, so `unsafe` code cannot forge or resume a continuation the checker tracks by ownership. The read yields a linear `Cont` that `discard` cannot abandon (R-Linear). Run unchecked, reading the uninitialised slot fires the `raw` monitor.
//~ ERROR R-UnsafeOpaque @9
//~ ERROR R-UnsafeOpaque @10
//~ ERROR R-Linear @11
//~ UNCHECKED violation raw
fn main[al: Alloc]() -> Int {
    let p = alloc_raw<Cont[Int, once]>[al](1usize);
    let c = unsafe { ptr_read(p) };
    discard c;
    0
}
