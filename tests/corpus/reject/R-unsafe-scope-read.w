// corpus.md §5.W.2 R-unsafe-scope-read ❌ R-UnsafeScope

// `ptr_read` outside `unsafe` of a slot never written: rejected as R-UnsafeScope; run unchecked, reading the uninitialised slot fires the `raw` monitor.
//~ ERROR R-UnsafeScope @8
//~ UNCHECKED violation raw
fn main[al: Alloc]() -> Int {
    let p = alloc_raw<Int>[al](1usize);
    ptr_read(p)
}
