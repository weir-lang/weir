// corpus.md §5.X.2 R-bound-frame-refuse ❌ R-Bound: a suspending call cycle's frames are chunks of an `Alloc` whose `alloc` may refuse
//
// Probe P3c of the effect-bounds audit (docs/research/effect-bounds.md §2.3): `even` and `odd` take their frames from `a` (R-FrameAlloc clause 5), supplied `Refuse`, whose `alloc` aborts. A frame chunk is taken at the call, where no rule charges an A edge, so a frame capability's `alloc` is `tail` (clause 13), inferred into `even`'s and `odd`'s bounds; `main`'s `Refuse` fails `even`'s (R-Bound). Before, the call was accepted and its frames came from the root heap by static identity, `Refuse`'s clause running for none. Unchecked, the interpreter takes no chunk (the checker names the calls), so no monitor sees it.
//~ ERROR R-Bound @13
effect Yield { once op yield_(v: Int) -> Unit; tail op total() -> Int; }
handler Sum(mut n: Int) for Yield {
    once yield_(v: Int) cont k { self.n = self.n +% v; resume k(()) }
    tail total() { self.n }
}
handler Refuse for Alloc shared { fallible alloc(l: Layout) { event("refused"); abort(0) } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn even[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); odd[y, a](i -% 1) } else { () } }
fn odd[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); even[y, a](i -% 1) } else { () } }
fn main() -> Int { with r = Refuse { with s = Sum(0) { even[s, r](6); s.total() } } }
