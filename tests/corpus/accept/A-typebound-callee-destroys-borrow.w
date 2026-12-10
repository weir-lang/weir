// corpus.md §5.V A-typebound-callee-destroys-borrow ✅ R-TypeBound: a callee destroying an `&T`, or a `forget` struct over `T` that only borrows one, destroys no `T`, so `refs` takes `T` unbounded and `count`, under `T: drops {al}`, calls it at `Box[_] P` (decision 10107)
// What a call destroys of the caller's type parameters is what destroying the type argument would (R-TypeBound clause 13): its drop row's parameters and those its glue reaches behind raw storage, as at a `destroy`. Was R-TypeBound at `count`'s call: every parameter the argument named, a borrow's referent and a `forget` struct's arguments included, counted as destroyed (the agent benchmark's `ref-buf-callee`, a `Buf<&T>` built by `iter().nth`).
//~ OUTCOME value 2
struct P: forget { x: Int }
struct It<T>: forget { r: &T }
fn gone<U>(x: U) -> Int { destroy x; 1 }
fn refs<T>(x: &T) -> Int { let n = gone<&T>(x); n +% gone<It<T>>(It<T> { r: x }) }
fn count<T: drops {al}>[al: Alloc](x: T) -> Int { let n = refs<T>(&x); destroy x; n }
fn main[al: Alloc]() -> Int { count<Box[_] P>[al](new[al] P { x: 1 }) }
