// corpus.md §5.S.6 A-noalias-whole-store-moves-out ✅ value 1: a marked `&mut` of a box's contents has its value moved out by `replace` with a nullary variant, and the moved-out value is moved on by its new owner (decision 8850)
// `replace(t, Empty)` stores over the box's contents whole (`replace_whole`): the old `Full(P)` moves out with its `P` into `old`, a local's storage, which no pointer based on `t` reaches (native code copies it out of `*t` and passes the copy). The footprint is computed again over the slots of both layouts: `Empty` has none, and before decision 8850 only the new layout's slots were noted, so the footprint kept the moved-out `P` and the move of `old` into `eat` fired `noalias` (selfhost/fill.weir's `fill_at`, round r8600). Natively `value 1` at -O0 and -O2, `t` marked `noalias`.
//~ OUTCOME value 1
struct P: forget { v: Int }
enum E: forget { Empty, Full(P) }
fn eat(e: E) -> Int { match e { Empty => 0, Full(p) => p.v } }
fn fill_at(t: &mut E) -> Int {
    let old = replace(t, Empty);
    eat(old)
}
fn main[al: Alloc]() -> Int {
    let b = new[al] (Full(P { v: 1 }));
    let r = fill_at(&mut *b);
    destroy b;
    r
}
