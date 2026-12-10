// corpus.md §5.S.2 A-loan-received-recursive-generic-rc ✅ value 1: a generic nested 24 deep in a parameter, each level holding an `Rc` of a borrow of its own instance (decision 7266)
// The walk goes through the `Rc` to the borrow it holds: 23 position types, one stand-in each (a stand-in per way down took 5 s). Value 1.
//~ OUTCOME value 1
struct N<T>: destruct { a: T, r: Rc[home] &N<T>[home] }
fn f(x: &N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<Int>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]) -> Int { 5 }
fn main() -> Int { 1 }
