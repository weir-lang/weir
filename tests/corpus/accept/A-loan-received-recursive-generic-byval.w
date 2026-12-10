// corpus.md §5.S.2 A-loan-received-recursive-generic-byval ✅ value 1: a generic nested 24 deep in a parameter, each level holding by value a struct that borrows its own instance (decision 7266)
// 23 position types `&N<…>`, one stand-in each (a stand-in per way down took 5 s). Value 1.
//~ OUTCOME value 1
struct W<T>: destruct { r: &N<T> }
struct N<T>: destruct { a: T, w: W<T> }
fn f(x: &N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<Int>>>>>>>>>>>>>>>>>>>>>>>>) -> Int { 5 }
fn main() -> Int { 1 }
