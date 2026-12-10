// corpus.md §5.K.6 R-home-with-second-cap ❌ R-Home, R-UnusedCap: a `with` supplies a handler two capabilities serving different regions (the root's and an arena's), and the handler allocates its result through the second
// Decision 2902 (hole). The `with` fixed the handler's regions (its `_`, or a region parameter `r`) from the first capability and dropped the second, so the result was typed in the first's region while its storage is the arena's; now the second capability's region must agree, R-Home at the `with`. Shapes: two `Alloc`s (`two`), a `Free` then an `Alloc` (`mixed`), a region parameter (`param`), an `Alloc` handler allocating through its second capability (`allocator`, `raw` monitor when reached). Unchecked, the arena is released with the box live (region-liveness monitor).
//~ ERROR R-Home @24
//~ ERROR R-Home @32
//~ ERROR R-Home @40
//~ ERROR R-Home @48
//~ ERROR R-UnusedCap @13
//~ ERROR R-UnusedCap @14
//~ ERROR R-UnusedCap @16
//~ UNCHECKED violation region-identity
struct V: forget { x: Int }
effect Mk { tail op mk() -> Box[_] V; }
handler H[a1: Alloc, a2: Alloc] for Mk { tail mk() { new[a2] V { x: 5 } } }
handler F[fr: Free, a2: Alloc] for Mk { tail mk() { new[a2] V { x: 5 } } }
effect MkAt<S> { tail op mk() -> S; }
handler P<r: region>[a1: Alloc[r], a2: Alloc[r]] for MkAt<Box[r] V> { tail mk() { new[a2] V { x: 5 } } }
handler Tr2[up: Alloc, b: Alloc] for Alloc region up {
    tail alloc(l: Layout) { b.alloc(l) }
    tail free(m: Mem[_]) { b.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { b.resize(m, l) }
}
fn two[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { with h = H[al, a.alloc] { h.mk() } };
    destroy a;
    let n = p.x;
    destroy p;
    n
}
fn mixed[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { with h = F[al, a.alloc] { h.mk() } };
    destroy a;
    let n = p.x;
    destroy p;
    n
}
fn param[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { with h = P[al, a.alloc] { h.mk() } };
    destroy a;
    let n = p.x;
    destroy p;
    n
}
fn allocator[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { with t = Tr2[al, a.alloc] { new[t] V { x: 5 } } };
    destroy a;
    let n = p.x;
    destroy p;
    n
}
fn main[al: Alloc]() -> Int { two[al]() +% mixed[al]() +% param[al]() +% allocator[al]() }
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
