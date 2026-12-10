// corpus.md §5.J A-bound-supply-generic-int-arg ✅ R-BoundSupply: R-bound-supply-generic-owner-arg's callee instantiated at `Int`, which carries nothing (decision 11383; value 1)
// An argument at a type parameter carries what its type argument's value does (R-BoundSupply clause 2): an `Int` carries no backing, so `quiet` holds nothing at the call.
//~ OUTCOME value 1
limit quiet = names only {} ground {halt};
fn rt<T>(x: T) -> Unit within quiet { destroy x }
fn main() -> Int { rt<Int>(3); 1 }
