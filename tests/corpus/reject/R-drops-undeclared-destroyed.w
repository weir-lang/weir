// corpus.md §5.W.4 R-drops-undeclared-destroyed ❌ R-TypeBound: a function destroying its `T` with the default bound
// `kill` destroys `x: T` with no capability, so `T`'s bound `drops {}` is checked at the call: a box needs `Free`.
//~ ERROR R-TypeBound @8
//~ UNCHECKED violation ambient
struct P: forget { x: Int }
fn kill<T>(x: T) -> Unit { destroy x }
fn main[a: Alloc]() -> Int {
    kill<Box[_] P>(new[a] P { x: 1 });
    0
}
