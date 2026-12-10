// corpus.md §5.X.2 R-framealloc-rec-suspend ❌ R-FrameAlloc
//
// As A-framealloc-rec-suspend without the `Alloc` parameters: each frame of the cycle nests in its caller's, and the program decides how deep (R-FrameAlloc clause 5). Static only: the interpreter keeps frames as data, so no monitor sees the missing allocator.
//~ ERROR R-FrameAlloc @11
//~ ERROR R-FrameAlloc @12
effect Yield { once op yield_(v: Int) -> Unit; tail op total() -> Int; }
handler Sum(mut n: Int) for Yield {
    once yield_(v: Int) cont k { self.n = self.n +% v; resume k(()) }
    tail total() { self.n }
}
fn even[y: Yield](i: Int) -> Unit { if i > 0 { y.yield_(i); odd[y](i -% 1) } else { () } }
fn odd[y: Yield](i: Int) -> Unit { if i > 0 { y.yield_(i); even[y](i -% 1) } else { () } }
fn main() -> Int { with s = Sum(0) { even[s](4); s.total() } }
