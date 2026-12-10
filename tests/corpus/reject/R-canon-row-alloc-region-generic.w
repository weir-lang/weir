// corpus.md §5.K.168 R-canon-row-alloc-region-generic ❌ R-Canon: R-canon-row-alloc-region through `get<T: canon(Decode)>[al: Alloc]`, whose installation at a type parameter binds no region the row's `Alloc` serves
// Decision 2907 (hole 2802; decision 2800, hole 2702, the probe of decision 2702, before it). Inside `get` the installation at `T` cannot tie the region `al` serves to the result's type, so the declaration names it nowhere: R-Canon at the `canon`. Decision 2800's R-Escape at the reads (the result holding `al`'s instance, so `a`) is removed as subsumed. Unchecked, the arena is released with the box live.
//~ ERROR R-Canon @14
//~ UNCHECKED violation region-identity
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Alloc }; }
struct Res: forget { n: Int }
handler DecBox[al: Alloc] for Decode<Box[_] Res> { fallible decode(n: Int) { new[al] Res { n: n } } }
canon Decode<Box[_] Res> = DecBox;
fn get<T: canon(Decode)>[al: Alloc]() -> T {
    with h = canon Decode<T>[al] { h.decode(5) }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { get<Box[heap] Res>[a.alloc]() };
    destroy a;
    let n = p.n;
    destroy p;
    n
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
