// corpus.md §5.W.24 A-prefetch ✅ W-Type: `prefetch(p)` and `prefetch_write(p)` of a reference to a sized place or of a raw pointer are a `Unit` that accesses nothing (one `llvm.prefetch`, decision 9423): the reference's borrow is checked as any operand's, while a raw pointer may be past its block's end or freed, since the hint reads no slot and the `raw` monitor sees no access
// The array is read after both hints: 1 + 2; the raw block holds 7 in its one slot.
//~ OUTCOME value 10
struct Pair: forget { a: Int, b: Int }
fn main[al: Alloc, f: Free]() -> Int {
    let x = Pair { a: 1, b: 2 };
    prefetch(&x);
    prefetch_write(&x.b);
    let r = &x;
    prefetch(r);
    let p = alloc_raw<Int>[al](1usize);
    prefetch(ptr_offset(p, 9usize));
    let v = unsafe { ptr_write(p, 7); ptr_read(p) };
    unsafe { free_raw[f](p, 1usize) };
    prefetch_write(p);
    x.a +% r.b +% v
}
