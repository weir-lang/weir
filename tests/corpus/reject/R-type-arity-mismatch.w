// corpus.md §5.V R-type-arity-mismatch ❌ W-TypeArity
// Supplying the wrong number of type arguments to a generic type or function is W-TypeArity.
//~ ERROR W-TypeArity @6
//~ UNCHECKED ill-formed
fn id<T: copy>(x: T) -> T { x }
fn main() -> Int { id<Int, Int>(1) }
