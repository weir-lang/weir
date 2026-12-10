// corpus.md §5.X.2 A-framealloc-rec-suspend ✅ R-FrameAlloc
//
// `even` and `odd` call each other across `yield_`, a `once` op: each call has an S edge and lies on a cycle, so each callee takes an `Alloc` parameter its frame comes from (R-FrameAlloc clause 5). `fact` recurses without suspending and `twice` suspends off any cycle: neither needs one.
//~ OUTCOME value 35
//~ TRACE y, y, y, y, y, y
effect Yield { once op yield_(v: Int) -> Unit; tail op total() -> Int; }
handler Sum(mut n: Int) for Yield {
    once yield_(v: Int) cont k { self.n = self.n +% v; event("y"); resume k(()) }
    tail total() { self.n }
}
fn even[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); odd[y, a](i -% 1) } else { () } }
fn odd[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); even[y, a](i -% 1) } else { () } }
fn fact(n: Int) -> Int { if n == 0 { 1 } else { n +% fact(n -% 1) } }
fn twice[y: Yield]() -> Unit { y.yield_(0); y.yield_(0) }
fn main[a: Alloc]() -> Int { with s = Sum(0) { even[s, a](4); twice[s](); s.total() +% fact(3) +% 18 } }
