// corpus.md §5.K.196 R-mut-gate-canon-fixed-region-beside-param ❌ R-Canon: R-canon-handled-fixed-region with `Id<s: region>`: a region parameter of the handler matches only the region it names, so the fixed `heap` still binds to itself and the arena's `Box[a] P` does not resolve (R-Canon clause 8, decision 4551)
// (kills `src/check/reflect.rs:395:76: replace && with || in Index<'p>::unbound`, as of c44e5395, under which any region-sort parameter made `heap` a region parameter and the installation was accepted)
//~ ERROR R-Canon @12
//~ UNCHECKED violation region-identity
effect K3<Self_> { tail op k(x: Self_) -> Box[heap] P row {}; }
struct P: forget { n: Int }
handler Id<s: region> for K3<Box[heap] P> { tail k(x: Box[heap] P) { x } }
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
