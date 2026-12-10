// corpus.md §5.X.3 A-framealloc-nested-clause-counted ✅ R-FrameAlloc clause 6: a clause run above a clause's non-tail `resume` takes its frame chunk from the handler's first Δ_inst `Alloc`, which a counting user handler sees in both backends
// `yield_` resumes outside its tail position, so the body's next `yield_` runs the clause again above the first (clause 6): the second and third runs each take a chunk from `Twice`'s `al`, here `Count` over the root, and give it back when they return, innermost first; the first, run by the `with`'s own loop, takes none. Natively the nested runs are called from the resuming clause's drive loop, which takes the chunk at every such run whether or not the frame pass makes the clause a step function (decision 5740).
//~ OUTCOME value ()
//~ TRACE chunk, chunk, after, f, after, f, after
handler Count[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) {
        if l.size == 2048usize { event("chunk") } else { event("a") };
        up.alloc(l)
    }
    tail free(p: Mem[_]) { event("f"); up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
effect Yield { once op yield_(v: Int) -> Unit; }
handler Twice[al: Alloc](mut n: Int) for Yield {
    once yield_(v: Int) cont k { self.n = self.n +% v; resume k(()); event("after"); () }
}
fn main[al: Alloc]() -> Unit {
    with c = Count[al] { with s = Twice[c](0) { s.yield_(1); s.yield_(2); s.yield_(3) } }
}
