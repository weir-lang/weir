// corpus.md §5.K.168 R-canon-handled-fixed-region ❌ R-Canon: a canonical handler for `K3<Box[heap] P>` returns its argument as `Box[heap] P`, installed at an arena's `Box[a] P`, which does not resolve: the fixed region binds to itself
// Decision 4374 (hole, found by the R-Canon §2.3 attempt, decision 4370): matched as if in any region, the arena box came back typed `heap`. Since decision 4551 resolution binds a fixed region of the handled types to itself (R-Canon clause 8), so the installation is R-Canon, not the `canon` (A-canon-handled-fixed-region-at). Unchecked, the arena is released with the box live.
//~ ERROR R-Canon @12
//~ UNCHECKED violation region-identity
effect K3<Self_> { tail op k(x: Self_) -> Box[heap] P row {}; }
struct P: forget { n: Int }
handler Id for K3<Box[heap] P> { tail k(x: Box[heap] P) { x } }
canon K3<Box[heap] P> = Id;
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { n: 7 } };
    let c = with h = canon K3<Box[a] P> { h.k(b) };
    destroy a;
    let n = c.n;
    destroy[fr] c;
    n
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
