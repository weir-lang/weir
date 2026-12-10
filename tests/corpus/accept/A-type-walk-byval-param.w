// corpus.md §5.K.43 A-type-walk-byval-param ✅ value 1: three generic structs recursing through borrows that hold their argument by value, nested 12 deep: each type walk enters a (query, instance) pair once (decision 7276)
// `spikes/r7100-index-walks/stress.py` kind `byval`, use `param`, at n = 12, the smallest n master 6a3eca4b5 did not check in 10 s: `interior_mut_borrow` walked every path through the declarations, cutting only on its own path. Entered once per (query, instance), it checks in milliseconds.
//~ OUTCOME value 1
struct A<T>: destruct { a: T, b: &B<T> }
struct B<T>: destruct { a: T, c: &C<T> }
struct C<T>: destruct { a: T, d: &A<T> }
fn u(x: &A<A<A<A<A<A<A<A<A<A<A<A<Int>>>>>>>>>>>>) -> Int { 5 }
fn main() -> Int { 1 }
