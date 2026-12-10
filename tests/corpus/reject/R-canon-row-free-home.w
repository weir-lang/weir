// corpus.md §5.K.168 R-canon-row-free-home ❌ R-Canon: R-canon-row-free-region with the box in the argument's home, `canon Consume<G[_]>`: `DropIt`'s `fr` serves the installation's region, where resolution binds the declaration's `_`, and the arena's `free` serves another than the heap `G` is in (decision 5210; R-DropRow at the `canon` from decision 2701)
// Decision 2701. Resolution matches `G[_]` at `G[heap]` regions aside, so the declaration cannot tie the box's region to the region of the `Free` an installation supplies. Decision 2907 (hole 2802): the row `Free` serving a region the handled type does not name is R-Canon at the `canon` too. Unchecked, the clause frees the box in `heap` with only the arena's `Free` in scope (ambient monitor).
//~ ERROR R-Canon @14
//~ UNCHECKED violation ambient
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row { Free }; }
handler DropIt<T>[fr: Free] for Consume<T> { tail consume(x: T) { destroy x } }
struct V: forget { x: Int }
struct G: destruct { b: Box[home] V }
canon Consume<G[_]> = DropIt<G[_]>;
fn main[al: Alloc]() -> Int {
    let g = G { b: new[al] V { x: 5 } };
    let a = arena[al]();
    let n = with a {
        with h = canon Consume<G>[a.free] { h.consume(g) };
        1
    };
    destroy a;
    n
}
