// corpus.md §5.W.2 A-alloc-delegate-resize ✅ R-Linear: a safe delegating allocator borrows the block it is asked to resize and forwards it with the new layout; the root declines, so `buf_push` moves the elements (value 3, trace `alloc, resize, alloc, free, free`)

// `resize(m: &mut Mem[_], l: Layout)` borrows the block and consumes the new request; `free(m: Mem[_])` consumes the block, and its allocator knows its size (decision 653). Each clause forwards exactly what it holds, so linearity checks it gives back every block once.
//~ OUTCOME value 3
//~ TRACE alloc, resize, alloc, free, free
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
handler Trace[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("alloc"); up.alloc(l) }
    tail free(m: Mem[_]) { event("free"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { event("resize"); up.resize(m, l) }
}
fn main[al: Alloc]() -> Int {
    with a = Trace[al] {
        let v = buf_with_capacity<Int>[a](1usize);
        buf_push<Int>[a](&mut v, 1);
        buf_push<Int>[a](&mut v, 2);
        buf_push<Int>[a](&mut v, 3);
        let n = v.len;
        destroy[a] v;
        if n == 3usize { 3 } else { 0 }
    }
}
