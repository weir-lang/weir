// corpus.md §5.S.2 A-loan-received-recursive-generic-payload ✅ value 1: a generic nested 24 deep in a parameter, each level holding an enum whose payload borrows its own instance (decision 7266)
// 23 position types `&N<…>`, one stand-in each (a stand-in per way down took 5 s). Value 1.
//~ OUTCOME value 1
enum L<T>: destruct { Nil, Cons(&N<T>) }
struct N<T>: destruct { a: T, l: L<T> }
fn f(x: &N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<Int>>>>>>>>>>>>>>>>>>>>>>>>) -> Int { 5 }
fn main() -> Int { 1 }
