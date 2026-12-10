// corpus.md §5.S.6 R-noalias-whole-store-after-move-out ❌ R-Loan: a marked `&mut` of a box's contents, emptied by `replace` with a nullary variant, handed beside a closure storing a new value over the box's contents (decision 8850)
// A-noalias-whole-store-moves-out's neighbour with a real second route: the footprint computed again after `replace(t, Empty)` drops the moved-out `P` but keeps the contents' own slots, the old layout's included. Unchecked, `f()` stores `Full(P { v: 2 })` over the contents through `b`, writing the slot `t` wrote: `noalias`.
//~ ERROR R-Loan @15
//~ UNCHECKED violation noalias
struct P: forget { v: Int }
enum E: forget { Empty, Full(P) }
fn eat(e: E) -> Int { match e { Empty => 0, Full(p) => p.v } }
fn fill_at(t: &mut E, f: fn() -> Unit) -> Int {
    let old = replace(t, Empty);
    f();
    eat(old)
}
fn main[al: Alloc]() -> Int {
    let b = new[al] (Full(P { v: 1 }));
    let r = fill_at(&mut *b, || -> Unit { let o = replace(&mut *b, Full(P { v: 2 })); });
    destroy b;
    r
}
