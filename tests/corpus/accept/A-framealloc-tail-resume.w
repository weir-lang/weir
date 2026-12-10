// corpus.md §5.X.3 A-framealloc-tail-resume ✅ R-FrameAlloc
//
// Every `resume` is in tail position, through an `if`, a `match` arm, a block and a `return`: the clause returns the continuation to its delimiter, a trampoline, so no frame outlives it and `Pick` needs no `Alloc` (R-FrameAlloc clause 7).
//~ OUTCOME value 3
//~ TRACE a, b, c
effect E { once op a(x: Int) -> Int; }
enum M: forget copy { One(Int), Zero }
handler Pick for E {
    once a(x: Int) cont k {
        if x == 0 { event("a"); resume k(1) } else {
            match One(x) {
                One(v) => { if v == 1 { event("b"); return resume k(1) } else { () }; event("c"); { resume k(v -% 1) } },
                Zero => resume k(0),
            }
        }
    }
}
fn main() -> Int { with p = Pick { p.a(0) +% p.a(1) +% p.a(2) } }
