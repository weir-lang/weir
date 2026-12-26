// corpus.md §5.K.207 R-dyn-own-param-glue-by-a-callee ❌ R-Dyn: a boxed closure hands a value of the function's type parameter to a function that destroys it
// As by a `destroy` of its own.
//~ ERROR R-Dyn @5
fn eat<T>(x: T) -> Unit { destroy x }
fn g<T: portable owned>[al: Alloc]() -> Box[_] dyn fn(T) -> Unit { dyn[al] |x: T| -> Unit { eat<T>(x) } }
fn main() -> Int { 1 }
