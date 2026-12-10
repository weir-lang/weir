// corpus.md §5.K.203 A-framealloc-tail-drive-no-chunk ✅ R-FrameAlloc clauses 6–7: a clause entered past another clause's tail `resume` runs from the `with`'s loop, so it takes no frame chunk, though the handler has a nesting drive elsewhere
// (kills `src/check/index.rs:1036:9: replace Index<'p>::nesting_drive -> bool with true` and `src/check/index.rs:1057:29: replace && with || in Index<'p>::clause_drives`; decision 6230) `Twice`'s `yield_` resumes outside its tail position, so `Twice` takes frames from `al`, here `Count`; but the body performs only `tick`, whose `resume` is in tail position: the second `tick`'s clause runs above that tail drive, which goes back to the `with`'s loop, and takes no chunk (A-framealloc-nested-clause-tail-walk takes one only above `yield_`'s drive). Either mutant counted the tail `resume` as nesting, and the second `tick` took a chunk. Trace `t, t`.
//~ OUTCOME value ()
//~ TRACE t, t
// --- shared setup ---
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
    with c = Count[al] { with s = Twice[c](0) { s.tick(); s.tick() } }
}
