// corpus.md §5.K.207 R-dyn-own-param-glue-in-a-boxed-body ❌ R-Dyn: a boxed closure destroys an `Option` of the function's type parameter, whose glue may take what no `dyn` call supplies
// What the code destroys of a type parameter around it is not known where it is boxed.
//~ ERROR R-Dyn @4
fn g<T: portable owned>[al: Alloc]() -> Box[_] dyn fn(Option<T>) -> Unit { dyn[al] |x: Option<T>| -> Unit { destroy x } }
fn main() -> Int { 1 }
