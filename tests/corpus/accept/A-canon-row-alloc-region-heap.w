// corpus.md §5.K.168 A-canon-row-alloc-region-heap ✅ R-Canon clause 8: `DecBox` is region-bound, `get` installs `canon Decode<T>` with its `Alloc` serving its `_`, and `main` instantiates `T = Box[heap] Res` with the root's `Alloc`, so the box is in `heap` as its type says (value 5)
// Decision 4451: resolution binds `DecBox`'s `_` to the region the installation's row `Alloc` serves, and an instantiation resolves a `canon` bound in the region the callee's `_` is there; this was the reject R-canon-row-alloc-region-heap, decision 2907's precision cost. Its arena twins (R-canon-row-alloc-region*) stay rejects, now at the instantiation or installation.
//~ OUTCOME value 5
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Alloc }; }
struct Res: forget { n: Int }
handler DecBox[al: Alloc] for Decode<Box[_] Res> { fallible decode(n: Int) { new[al] Res { n: n } } }
canon Decode<Box[_] Res> = DecBox;
fn get<T: canon(Decode)>[al: Alloc]() -> T {
    with h = canon Decode<T>[al] { h.decode(5) }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { get<Box[heap] Res>[al]() };
    destroy a;
    let n = p.n;
    destroy p;
    n
}
