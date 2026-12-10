// corpus.md §5.X.2 A-framealloc-rec-counted ✅ R-FrameAlloc: each frame of a suspending call cycle is a chunk taken by the supplied `Alloc`'s `alloc`, which a counting user handler sees
//
// `even` and `odd` take their frames from `a` (R-FrameAlloc clause 5), here `Count` over the root: each of the four calls on the cycle takes one chunk, `Layout { 2048, 16 }`, by `Count`'s `alloc` at the call and gives it back by its `free` once the callee returns, innermost first, so the count is 4 and the trace pairs them. The first call, from `main`, is on no cycle and takes none. Natively the same clauses run at the same calls, so `tests/native.rs` prints the same trace; `Sum`'s clause runs in place (decision 11020), so the callees do not step and the chunk goes unused (it is the frame where the layout pass makes the callee a step function).
//~ OUTCOME value 14
//~ TRACE chunk, chunk, chunk, chunk, f, f, f, f
effect Yield { once op yield_(v: Int) -> Unit; tail op total() -> Int; }
handler Sum(mut n: Int) for Yield {
    once yield_(v: Int) cont k { self.n = self.n +% v; resume k(()) }
    tail total() { self.n }
}
handler Count[up: Alloc](mut n: &mut Int) for Alloc region up {
    tail alloc(l: Layout) {
        *self.n = *self.n +% 1;
        if l.size == 2048usize { event("chunk") } else { event("a") };
        up.alloc(l)
    }
    tail free(p: Mem[_]) { event("f"); up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn even[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); odd[y, a](i -% 1) } else { () } }
fn odd[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); even[y, a](i -% 1) } else { () } }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let t = with c = Count[al](&mut n) { with s = Sum(0) { even[s, c](4); s.total() } };
    t +% n
}
