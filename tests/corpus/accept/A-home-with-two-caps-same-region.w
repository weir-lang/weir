// corpus.md §5.K.6 A-home-with-two-caps-same-region ✅ R-home-with-second-cap's neighbour: the two capabilities serve the same region
// Decision 2902. `H[a.alloc, a.alloc]` and `P[al, al]` fix the handler's region once and the second capability agrees, so the result's region is the storage's (value 10). Natively the arena form's result is the arena's (decision 3000; before it, decision 2908's abort) and the region parameter's is a heap box `destroy p` frees (before, never freed).
//~ OUTCOME value 10
struct V: forget { x: Int }
effect Mk { tail op mk() -> Box[_] V; }
handler H[a1: Alloc, a2: Alloc] for Mk { tail mk() { let t = new[a1] V { x: 0 }; destroy[a1] t; new[a2] V { x: 5 } } }
effect MkAt<S> { tail op mk() -> S; }
handler P<r: region>[a1: Alloc[r], a2: Alloc[r]] for MkAt<Box[r] V> { tail mk() { let t = new[a1] V { x: 0 }; destroy[a1] t; new[a2] V { x: 5 } } }
fn two[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { with h = H[a.alloc, a.alloc] { h.mk() } };
    let n = p.x;
    destroy p;
    destroy a;
    n
}
fn param[al: Alloc]() -> Int {
    let p = with h = P[al, al] { h.mk() };
    let n = p.x;
    destroy p;
    n
}
fn main[al: Alloc]() -> Int { two[al]() +% param[al]() }
