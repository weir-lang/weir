// corpus.md §5.K.50 A-alloc-delegate-resize-arena ✅ R-Owner: a delegating allocator over an arena's `alloc` forwards `resize`, which the arena declines, so `buf_push` moves the elements (value 2, trace `alloc, resize, alloc, free, free`)
// (kills `src/interp.rs:2984:21: delete match arm "resize" in M<'a, 'p, 't>::perform`) A-alloc-delegate-resize forwards to the root; here `up.resize` is performed on the arena's own instance, which grows nothing a clause hands it and answers `false`.
//~ OUTCOME value 2
//~ TRACE alloc, resize, alloc, free, free
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
handler Trace[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("alloc"); up.alloc(l) }
    tail free(m: Mem[_]) { event("free"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { event("resize"); up.resize(m, l) }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = with a { with t = Trace[a.alloc] {
        let v = buf_with_capacity<Int>[t](1usize);
        buf_push<Int>[t](&mut v, 1);
        buf_push<Int>[t](&mut v, 2);
        let n = v.len;
        destroy[t] v;
        n
    } };
    destroy a;
    if n == 2usize { 2 } else { 0 }
}
