// corpus.md §5.S.2 A-loan-received-recursive-generic-borrow ✅ value 1: a parameter whose type nests a generic 26 deep, each level boxing a borrow of its own instance, gets one stand-in per position type (decision 7266)
// `N<T>` holds `M<T>`, whose payload boxes `&N<T>`: the 26 instances of `N` that `x`'s type nests by value are 25 borrow positions below `*x`, each instance's storage holding those of all the instances inside it. A stand-in per way down made C(25, k - 1) of them at depth k, 726,205 down to the eight-level cut (16 s), and the check of mutant 20300 of A-generic-pair-deep, 64 levels, never ended (spikes/r7100-entry/hang/). Positions of one type share a stand-in: 25. Value 1.
//~ OUTCOME value 1
enum M<T>: destruct { Leaf, More(Box[home] &N<T>[home]) }
struct N<T>: destruct { a: T, m: M<T>[home] }
fn tree(x: &N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<N<Int>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]>[_]) -> Int { 5 }
fn main() -> Int { 1 }
