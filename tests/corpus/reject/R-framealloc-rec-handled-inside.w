// corpus.md §5.X.2 R-framealloc-rec-handled-inside ❌ R-FrameAlloc
//
// The boundary of clause 5: `outer` installs `Gen` and calls `inner` under it, so that call has an S edge, and `inner` calls `outer` back with none. The cycle contains an S edge, so `inner` takes an `Alloc`, though each `outer` frame is a plain stack frame (the rule decides by the call graph and the call's edges, not by which frames nest). Static only.
//~ ERROR R-FrameAlloc @9
effect Yield { once op yield_(v: Int) -> Unit; }
handler Gen for Yield { once yield_(v: Int) cont k { resume k(()) } }
fn outer(n: Int) -> Int {
    with g = Gen {
        inner[g](n)
    }
}
fn inner[y: Yield](n: Int) -> Int { y.yield_(n); if n > 0 { outer(n -% 1) } else { 0 } }
fn main() -> Int { outer(2) }
