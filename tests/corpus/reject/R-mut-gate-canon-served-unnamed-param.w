// corpus.md §5.K.196 R-mut-gate-canon-served-unnamed-param ❌ R-Canon, R-UnusedCap: R-canon-row-alloc-region-generic with an `Alloc[r]` before the `Alloc` in `get`'s capability parameters: the callee's `_` is the region its `Alloc` parameter of no named region serves, `a`, not the `Alloc[r]`'s `heap` (R-Canon clause 8, decision 4451)
// (kills `src/check/calls.rs:821:61: replace == with != in Checker<'p>::instantiate` and `821:21: replace && with ||`, as of b3dd1345, under which `Alloc[r]` was taken for the serving parameter, the callee's `_` was `heap` and the instantiation was accepted)
//~ ERROR R-Canon @15
//~ ERROR R-UnusedCap @10
//~ UNCHECKED violation region-identity
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Alloc }; }
struct Res: forget { n: Int }
handler DecBox[al: Alloc] for Decode<Box[_] Res> { fallible decode(n: Int) { new[al] Res { n: n } } }
canon Decode<Box[_] Res> = DecBox;
fn get<r: region, T: canon(Decode)>[b: Alloc[r], al: Alloc]() -> T {
    with h = canon Decode<T>[al] { h.decode(5) }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { get<Box[heap] Res>[al, a.alloc]() };
    destroy a;
    let n = p.n;
    destroy p;
    n
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
