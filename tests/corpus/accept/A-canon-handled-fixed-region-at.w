// corpus.md §5.K.168 A-canon-handled-fixed-region-at ✅ R-Canon: R-canon-handled-fixed-region's `Id` for `K3<Box[heap] P>` installed at a `Box[heap] P`, the region it binds (value 7)
// Decision 4551 (R-Canon §2.3 attempt): a fixed region of the handled types binds to itself at resolution rather than being rejected at the `canon` (decision 4374).
//~ OUTCOME value 7
effect K3<Self_> { tail op k(x: Self_) -> Box[heap] P row {}; }
struct P: forget { n: Int }
handler Id for K3<Box[heap] P> { tail k(x: Box[heap] P) { x } }
canon K3<Box[heap] P> = Id;
fn main[al: Alloc, fr: Free]() -> Int {
    let b = new[al] P { n: 7 };
    let c = with h = canon K3<Box[heap] P> { h.k(b) };
    let n = c.n;
    destroy[fr] c;
    n
}
