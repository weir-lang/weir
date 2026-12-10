// corpus.md §5.K.196 R-mut-gate-canon-served-past-panic ❌ R-Canon, R-UnusedCap: R-canon-row-alloc-region-generic with a `Panic` before the `Alloc` in `get`'s capability parameters: the callee's `_` is the region its first region-serving capability parameter serves, `a`, not the `Panic`'s (R-Canon clause 8, decision 4451)
// (kills `src/check/calls.rs:821:21: replace && with || in Checker<'p>::instantiate`, as of b3dd1345, under which the `Panic` was taken for the serving parameter, the callee's `_` stayed `heap` and the instantiation was accepted)
//~ ERROR R-Canon @15
//~ ERROR R-UnusedCap @10
//~ UNCHECKED violation region-identity
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Alloc }; }
struct Res: forget { n: Int }
handler DecBox[al: Alloc] for Decode<Box[_] Res> { fallible decode(n: Int) { new[al] Res { n: n } } }
canon Decode<Box[_] Res> = DecBox;
fn get<T: canon(Decode)>[pn: Panic, al: Alloc]() -> T {
    with h = canon Decode<T>[al] { h.decode(5) }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let a = arena[al]();
    let p = with a { get<Box[heap] Res>[pn, a.alloc]() };
    destroy a;
    let n = p.n;
    destroy p;
    n
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
