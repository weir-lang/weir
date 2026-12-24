// corpus.md §5.D.1 A-region-write-op-raw-and-handle ✅ R-Spawn
// Neighbour of R-region-write-op-param: an op taking `Ptr[r] P` and `Ref[r] P` writes region `r` through the `Ref` only; the `Ptr` argument reaches `r` too, and its parameter type names it as raw storage, so the clause does not see the two as distinct storage (R-Spawn clause 15, decision 675). Nothing fixes `H`'s `r`, so it is `g`'s ambient region (R-Home clause 14).
//~ OUTCOME value 1
struct P: forget { n: Int }
effect E<A, B> { tail op w(p: A, q: B) -> Unit; }
handler H<r: region> for E<Ptr[r] P, Ref[r] P> { tail w(p: Ptr[r] P, q: Ref[r] P) { q.n = 1 } }
fn g(p: Ptr[_] P, q: Ref[_] P) -> Int {
    with h = H { h.w(p, q) };
    q.n
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let x = alloc_ref(a, P { n: 2 });
        let p = alloc_raw<P>[a.alloc](1usize);
        g(p, x)
    }
}
