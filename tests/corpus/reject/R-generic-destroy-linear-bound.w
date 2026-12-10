// corpus.md §5.V R-generic-destroy-linear-bound ❌ R-Linear
// Under `T: linear`, `destroy x` for `x: T` is rejected (R-Linear); instantiated at a linear struct `Tok`, unchecked execution trips the linear monitor.
//~ ERROR R-Linear @6
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
fn kill<T: linear>(x: T) -> Unit { destroy x }
fn main() -> Unit { kill<Tok>(Tok { n: 1 }) }
