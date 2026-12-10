// corpus.md §5.S.2 A-loan-received-recursive-generic-mutual ✅ value 1: three declarations recursing through borrows, `N<T>` to `M<T>` to `W<T>` to `&N<T>`, nested 40 deep in a parameter (decision 7266)
// Each of the 40 instances of `N` holds a boxed `&W<…>`, whose storage holds `&N<…>` of the same instance: a stand-in per way down took 9 s; one per position type, 79. Value 1.
//~ OUTCOME value 1
enum M<T>: destruct { Leaf, More(Box[home] &W<T>[home]) }
struct W<T>: destruct { n: &N<T> }
struct N<T>: destruct { a: T, m: M<T>[home] }
fn f(x: &N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<Int>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]) -> Int { 5 }
fn main() -> Int { 1 }
