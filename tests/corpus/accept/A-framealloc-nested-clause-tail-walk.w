// corpus.md §5.X.3 A-framealloc-nested-clause-tail-walk ✅ R-FrameAlloc clause 6: a clause entered past a tail `resume` of a clause that itself ran above a non-tail `resume` still runs above that drive, so it takes a frame chunk too, which a counting user handler sees
// (kills `src/interp.rs:2187:24: delete ! in M<'a, 'p, 't>::nested_clause_cap`) `yield_` resumes outside its tail position, so the body's `tick`s run above it: the first `tick`'s clause takes a chunk and gives it back at its tail `resume`, and the second `tick`, entered past that tail drive, finds `yield_`'s drive below it (decision 5740) and takes one again. The mutant stops the walk at the tail drive, so the second `tick` took none.
//~ OUTCOME value ()
//~ TRACE chunk, t, f, chunk, t, f, after
handler Count[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) {
        if l.size == 2048usize { event("chunk") } else { event("a") };
        up.alloc(l)
    }
    tail free(p: Mem[_]) { event("f"); up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
effect Yield {
    once op yield_(v: Int) -> Unit;
    once op tick() -> Unit;
}
handler Twice[al: Alloc](mut n: Int) for Yield {
    once yield_(v: Int) cont k { self.n = self.n +% v; resume k(()); event("after"); () }
    once tick() cont k { event("t"); resume k(()) }
}
fn main[al: Alloc]() -> Unit {
    with c = Count[al] { with s = Twice[c](0) { s.yield_(1); s.tick(); s.tick() } }
}
