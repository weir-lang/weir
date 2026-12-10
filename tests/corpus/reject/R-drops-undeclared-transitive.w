// corpus.md §5.W.4 R-drops-undeclared-transitive ❌ R-TypeBound: destroying through a callee destroys the caller's `T`
// `pass` hands `x` to `kill`, which destroys it: `pass`'s summary destroys `T` too.
//~ ERROR R-TypeBound @9
//~ UNCHECKED violation ambient
struct P: forget { x: Int }
fn kill<T>(x: T) -> Unit { destroy x }
fn pass<T>(x: T) -> Unit { kill<T>(x) }
fn main[a: Alloc]() -> Int {
    pass<Box[_] P>(new[a] P { x: 1 });
    0
}
