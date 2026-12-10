// corpus.md §5.S.2 A-loan-received-recursive-generic-ref ✅ value 1: a generic nested 24 deep in a parameter, each level holding a `Ref` to a borrow of its own instance (decision 7266)
// The walk goes through the region handle to the borrow it holds: 23 position types, one stand-in each (a stand-in per way down took 5 s). Value 1.
//~ OUTCOME value 1
struct N<T>: destruct { a: T, r: Ref[home] &N<T>[home] }
fn f(x: &N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<Int>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]) -> Int { 5 }
fn main() -> Int { 1 }
