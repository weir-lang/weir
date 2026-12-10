// corpus.md §5.S.2 A-loan-received-recursive-generic-buf ✅ value 1: a generic nested 24 deep in a parameter, each level holding a `Buf` whose elements borrow its own instance (decision 7266)
// The walk goes through the buffer's element pointer to the borrows its elements are: 23 position types, one stand-in each (a stand-in per way down took 9 s). Value 1.
//~ OUTCOME value 1
use std::buf::{Buf};
struct N<T>: destruct { a: T, v: Buf<&N<T>[home]>[home] }
fn f(x: &N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<Int>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]) -> Int { 5 }
fn main() -> Int { 1 }
