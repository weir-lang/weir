// corpus.md §5.G A-root-test-heap ✅ W-Root clause 3: a `#[test]` is a root, checked under the root's signatures, so in it `_` is `heap` and root `Free` serves `heap` as in `main` (decision 1050)
// R-root-test-heap-unrooted is the same function without `#[test]`. The test frees a `Box[_] N` and a `Box[heap] N` through `HeapFree[fr]`, which takes a `Free[heap]`; `main` calls the test with the root's capabilities (value (), trace `free, free`).
//~ OUTCOME value ()
//~ TRACE free, free
struct N: forget { x: Int }
handler HeapFree[f: Free[heap]] for Free region f shared { tail free(p: Mem[_]) { event("free"); f.free(p) } }
#[test]
fn reclaims[al: Alloc, fr: Free]() -> Unit {
    with hf = HeapFree[fr] {
        let p1: Box[_] N = new[al] N { x: 1 };
        destroy[hf] p1;
        let p2: Box[heap] N = new[al] N { x: 2 };
        destroy[hf] p2
    }
}
fn main[al: Alloc, fr: Free]() -> Unit { reclaims[al, fr]() }
