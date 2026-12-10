// corpus.md §5.K.168 R-canon-row-alloc-free-region ❌ R-Canon: R-canon-row-alloc-region with the box read and destroyed before `destroy a`: the result typed `Box[heap] Res` is freed through `heap`'s `free` while its storage is the arena's
// Decision 2907 (hole 2802, its probe `spikes/stdlib/gaps/canon_row_alloc_free_region.w`). `DecBox`'s row `Alloc` serves the installation's region, which resolution matches regions aside, so the declaration names it nowhere: R-Canon at the `canon`. Unchecked, `region-identity` reports `decode`'s result, a box in the arena typed `Box[heap] Res` (decision 12709): before it the interpreter freed the box by its object (value 5), and only a native build (which a rejected program cannot get) frees the arena's block through `heap` and aborts.
//~ ERROR R-Canon @10
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Alloc }; }
struct Res: forget { n: Int }
handler DecBox[al: Alloc] for Decode<Box[_] Res> { fallible decode(n: Int) { new[al] Res { n: n } } }
canon Decode<Box[_] Res> = DecBox;
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { with h = canon Decode<Box[heap] Res>[a.alloc] { h.decode(5) } };
    let n = p.n;
    destroy p;
    destroy a;
    n
}
//~ UNCHECKED violation region-identity
