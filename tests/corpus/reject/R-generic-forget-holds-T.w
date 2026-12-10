// corpus.md §5.V R-generic-forget-holds-T ❌ R-Forget: a `forget` struct may hold `Option<T>`, which is `forget` with `T` at `forget` (R-Kinds clause 3), but `Bad<D>` joins its argument's `destruct` (clause 5), so `forget` of it is refused
// Before decision 13090 the declaration itself was R-Kinds: `Option<T>` was read with `T` at its bound, `destruct` by default.
//~ ERROR R-Forget @6
struct D: destruct { n: Int } drop {}
struct Bad<T>: forget { x: Option<T> }
fn main() -> Unit { let b = Bad<D> { x: Some<D>(D { n: 1 }) }; forget b }
