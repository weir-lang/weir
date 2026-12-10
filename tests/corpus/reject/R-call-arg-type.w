// corpus.md §5.K.4 R-call-arg-type ❌ W-Type Arguments are typed against the callee's parameter types (R-Call)


//~ ERROR W-Type @7
//~ UNCHECKED ill-formed
fn twice(x: Int) -> Int { x +% x }
fn main() -> Int { twice("two") }
//| fn twice(x: Int) -> Int { x + x }
//| fn main() -> Int { twice("two") }
