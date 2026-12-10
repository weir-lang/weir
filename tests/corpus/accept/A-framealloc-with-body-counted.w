// corpus.md §5.X.2 A-framealloc-with-body-counted ✅ R-FrameAlloc clause 5: a `with` body on a suspending call cycle is its unit's code: the calls on the cycle take one chunk each, the body none, in both backends
// `even`'s `with` body suspends and calls `odd`, which calls `even`: natively the body is a step function on the cycle (decision 881). The calls clause 5 names, `odd` from the body and `even` from `odd`, take their chunks from `Count` (four of them), and the body's frame sits in `even`'s, in its chunk; the frame pass cuts the cycle at those calls, so the body takes none of its own (decision 5740). Paths on which the executor cancels a suspension halt.
//~ OUTCOME value ()
//~ OUTCOMES value () | halt "the executor cancelled the task"
//~ TRACE chunk, chunk, chunk, chunk, f, f, f, f
handler Count[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) {
        if l.size == 2048usize { event("chunk") } else { event("a") };
        up.alloc(l)
    }
    tail free(p: Mem[_]) { event("f"); up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
effect T { tail op t() -> Unit; }
handler U for T { tail t() { () } }
fn even[io: Io, a: Alloc](i: Int) -> Unit {
    if i > 0 { with u = U { io.readable(); odd[io, a](i -% 1); u.t() } } else { () }
}
fn odd[io: Io, a: Alloc](i: Int) -> Unit { if i > 0 { io.readable(); even[io, a](i -% 1) } else { () } }
fn main[al: Alloc]() -> Unit {
    with c = Count[al] { with io = LocalExecutor { even[io, c](4) } }
}
