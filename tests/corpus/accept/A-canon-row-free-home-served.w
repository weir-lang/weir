// corpus.md §5.K.168 A-canon-row-free-home-served ✅ R-Canon, R-DropRow: R-canon-row-free-home installed with a `Free` serving the heap `G` is in: the declaration's `_` binds to the installation's region, which its pool's `Free` serves (decision 5210)
// `DropIt`'s `fr` serves its `_`, so `DropIt` is region-bound, and resolution binds the `_` of `canon Consume<G[_]>` to the region the installation's `Free` serves (R-Canon clause 8); the declaration's pool serves that `_` (clause 11), where `G`'s glue frees its box. Here both are the heap: the clause frees the box with `fr` (trace `free`, from the glue's own event).
// --- shared setup ---
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row { Free }; }
handler DropIt<T>[fr: Free] for Consume<T> { tail consume(x: T) { destroy x } }
struct V: forget { x: Int }
struct G: destruct { b: Box[home] V } drop { event("free") }
canon Consume<G[_]> = DropIt<G[_]>;
// --- case ---
//~ OUTCOME value 1
//~ TRACE free
fn main[al: Alloc, fr: Free]() -> Int {
    let g = G { b: new[al] V { x: 5 } };
    with h = canon Consume<G>[fr] { h.consume(g) };
    1
}
