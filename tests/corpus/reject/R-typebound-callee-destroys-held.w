// corpus.md §5.V R-typebound-callee-destroys-held ❌ R-TypeBound: A-typebound-callee-destroys-borrow's neighbour: `own` hands `gone` a `Hold<T>` holding its `T` by value, which destroys that `T` with an empty pool, so `count`'s call at `Box[_] P` is refused (decision 10107)
// A struct holding `T` in a field is part of its drop row (R-DropRow clause 2), so the callee destroys it there.
//~ ERROR R-TypeBound @9
//~ UNCHECKED violation ambient
struct P: forget { x: Int }
struct Hold<T>: destruct { v: T }
fn gone<U>(x: U) -> Int { destroy x; 1 }
fn own<T>(x: T) -> Int { gone<Hold<T>>(Hold<T> { v: x }) }
fn count<T: drops {al}>[al: Alloc](x: T) -> Int { own<T>(x) }
fn main[al: Alloc]() -> Int { count<Box[_] P>[al](new[al] P { x: 1 }) }
