// corpus.md §5.W.4 R-drops-undeclared-with-destroyed ❌ R-TypeBound: a `with` of a handler whose clause destroys its `K` with the default bound
// `Take`'s clause destroys the `K` it is handed with no capability, so its summary destroys `K` and the `with` checks `K`'s bound `drops {}`: a box needs `Free` (decision 3840's neighbour).
//~ ERROR R-TypeBound @9
//~ UNCHECKED violation ambient
struct P: forget { x: Int }
effect Sink<K> { tail op put(k: K) -> Unit; }
handler Take<K> for Sink<K> { tail put(k: K) { destroy k } }
fn main[a: Alloc]() -> Int {
    with s = Take<Box[_] P> { s.put(new[a] P { x: 1 }) };
    0
}
