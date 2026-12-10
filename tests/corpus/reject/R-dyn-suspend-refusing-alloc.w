// corpus.md §5.K.203 R-dyn-suspend-refusing-alloc ❌ R-FrameAlloc: a suspending `dyn` call takes its frame from the `Alloc` it supplies, whose `alloc` must be `tail`
// (kills `src/check/calls.rs:2762:84: replace == with != in Checker<'p>::check_closure_call`; decision 6230) The box's type takes `g: Ys` before `a: Alloc`, and the call may suspend, so its frame is a chunk of the capability supplied for `a`, here `Refuse`, whose `alloc` may refuse (R-FrameAlloc clauses 12–14). The mutant took the box's first capability that is not an `Alloc`, `g`, which has no `alloc`. Static only: an unchecked run takes no clause 12 chunk.
//~ ERROR R-FrameAlloc @11
// --- shared setup ---
handler Refuse[up: Alloc] for Alloc shared region up { fallible alloc(l: Layout) { abort(()) } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
effect Ys { linear op yld(x: Int) -> Unit; }
handler Sum(mut acc: Int) for Ys { linear yld(x: Int) cont k { self.acc = self.acc +% x; resume k(()) } }
fn main[al: Alloc, fr: Free]() -> Unit {
    let f = dyn[al] fn[g: Ys, a: Alloc] |x: Int| -> Unit { g.yld(x) };
    // The frame's chunk comes from `r`.
    with r = Refuse[al] { with g = Sum(0) { f[g, r](1) } };
    destroy f
}
