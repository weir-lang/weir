// corpus.md §5.K.168 R-canon-row-alloc-region ❌ R-Canon: `canon Decode<Box[heap] Res>[a.alloc]` allocates its result in the arena while resolution types it in `heap`; read after `destroy a`
// Decision 2907 (hole 2802; decision 2800, hole 2702, before it). `DecBox`'s row `Alloc` serves the installation's region, which resolution (regions aside) and an installation at a type parameter leave unbound, so the declaration names it nowhere: R-Canon at the `canon`. Decision 2800's dependency of the op result on what the row's `Alloc` allocates in (R-Escape at the reads) is removed as subsumed. Unchecked, the arena is released with the box live.
//~ ERROR R-Canon @11
//~ UNCHECKED violation region-identity
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Alloc }; }
struct Res: forget { n: Int }
handler DecBox[al: Alloc] for Decode<Box[_] Res> { fallible decode(n: Int) { new[al] Res { n: n } } }
canon Decode<Box[_] Res> = DecBox;
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { with h = canon Decode<Box[heap] Res>[a.alloc] { h.decode(5) } };
    destroy a;
    let n = p.n;
    destroy p;
    n
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
