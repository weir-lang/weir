// corpus.md §5.X.2 A-framealloc-over-chunk-counted ✅ R-FrameAlloc clause 15: a frame larger than the chunk through a user `Alloc` is one request through it, so the count agrees across the backends
// `deep` keeps a 3200-byte array across its suspension, so natively its frame is larger than a chunk: it is taken whole through `Count`'s `alloc`, one request of its own layout rounded up to whole chunks, where the interpreter asks for one chunk; each of the three calls on the cycle counts one `alloc` and one `free` in both. The trace does not print the request's size, which differs (core.md R-FrameAlloc *Gap*). Value 0 + 1 + 2 + 3 = 6; paths on which the executor cancels a suspension halt.
//~ OUTCOME value 6
//~ OUTCOMES value 6 | halt "the executor cancelled the task"
//~ TRACE alloc, alloc, alloc, f, f, f
handler Count[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) {
        event("alloc");
        up.alloc(l)
    }
    tail free(p: Mem[_]) { event("f"); up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn deep[io: Io, a: Alloc](n: Int) -> Int {
    let buf: Array[400] Int = array_repeat(n, 400usize);
    io.readable();
    let r = if n > 0 { deep[io, a](n -% 1) } else { 0 };
    r +% array_get(&buf, 399usize)
}
fn main[al: Alloc]() -> Int {
    with c = Count[al] { with io = LocalExecutor { deep[io, c](3) } }
}
