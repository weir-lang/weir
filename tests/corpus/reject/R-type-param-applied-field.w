// corpus.md §5.K.40 R-type-param-applied-field ❌ W-Name, R-TypeBound: a field typed `A<Int>` for a type parameter `A` names an unknown type, not `A`'s argument
// Only a bare name is a type parameter (`Instance::field`, decision 564): `P<L>` does not hold an `L`, so `p` is not linear, and only `A: destruct` fails at `L`. Unchecked, the run never reads `p`: value 0. (kills `src/check/index.rs:266:39: replace match guard ts.is_empty() with true in Instance<'a>::field`: `p` would be linear and unconsumed, R-Linear at `f`)
//~ ERROR W-Name @6
//~ ERROR R-TypeBound @7
struct L: linear { n: Int }
struct P<A>: forget { a: A<Int> }
fn f(p: P<L>) -> Int { 0 }
fn main() -> Int { 0 }
