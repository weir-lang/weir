// corpus.md §5.V A-unsafe-fn ✅ R-UnsafeScope: an `unsafe fn` is called inside `unsafe`, whose author answers for what it asks; its own body is ordinary code, whose raw operations take a block of their own (clause 12)
// `nth` asks for `i` below the slots `p` has. `sum` keeps that promise by its loop, so its own callers owe nothing and it is no `unsafe fn`.
//~ OUTCOME value 42
unsafe fn nth(p: Ptr[heap] Int, i: usize) -> Int { let q = ptr_offset(p, i); unsafe { ptr_read(q) } }
fn sum[a: Alloc[heap]](x: Int, y: Int) -> Int {
    let p = alloc_raw<Int>[a](2usize);
    unsafe { ptr_write(p, x); ptr_write(ptr_offset(p, 1usize), y) };
    let n = unsafe { nth(p, 0usize) +% nth(p, 1usize) };
    unsafe { free_raw[a](p, 2usize) };
    n
}
fn main[a: Alloc[heap]]() -> Int { sum[a](40, 2) }
