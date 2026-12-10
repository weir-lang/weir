// corpus.md §5.W.4 R-drops-undeclared-closure ❌ R-TypeBound: a closure in a generic body destroys the body's `T`
// As R-drops-undeclared-destroyed with the `destroy` in a closure: what the closure does to `d`'s type parameters is `d`'s, so `d`'s summary destroys `T` and `d<Box[_] P>` needs a `drops` bound supplying `heap` (decision 673; the closure's record was dropped before).
//~ ERROR R-TypeBound @9
//~ UNCHECKED violation ambient
struct P: forget { x: Int }
fn d<T>(x: T) -> Unit { let f = |y: T| -> Unit { destroy y }; f(x) }
fn main[al: Alloc]() -> Int {
    let b = new[al] P { x: 5 };
    d<Box[_] P>(b);
    0
}
