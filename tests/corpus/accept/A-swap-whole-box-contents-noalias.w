// corpus.md §5.O.3 A-swap-whole-box-contents-noalias ✅ `swap(p, q)` of two `noalias` parameters pointing to two boxes' contents, each holding a struct inline, then read through both and handed on as two `&mut` fields: the two places stay disjoint (hole, found by review: the run's `noalias` footprints went stale)
// The interpreter exchanges two whole objects' contents in place; the inline `In` of `q`'s box moves into `p`'s, so `p`'s footprint and `q`'s are recomputed from what each holds now, as two `replace`s through a temporary leave them (`exchange_whole`). Natively two loads and two stores of disjoint memory.
//~ OUTCOME value 1223
struct In: destruct { x: Int }
struct Big: destruct { i: In, y: Int }
fn bump(l: &mut In, r: &mut In) -> Int {
    (*l).x = (*l).x +% 10;
    (*l).x *% 100 +% (*r).x
}
fn f(p: &mut Big, q: &mut Big) -> Int {
    swap(p, q);
    let s = (*p).i.x +% (*p).y;
    (*q).i.x = (*q).i.x +% s;
    bump(&mut (*p).i, &mut (*q).i)
}
fn main[al: Alloc]() -> Int {
    let a = new[al] Big { i: In { x: 1 }, y: 10 };
    let b = new[al] Big { i: In { x: 2 }, y: 20 };
    let r = f(&mut *a, &mut *b);
    destroy b;
    destroy a;
    r
}
