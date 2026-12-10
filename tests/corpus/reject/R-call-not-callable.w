// corpus.md §5.K.14 R-call-not-callable ❌ W-Type

// Calling a local that is not a `fn` value is a type error. (kills `src/check/calls.rs:629:25: replace != with == in Checker<'p>::check_call`)
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
fn main() -> Int { let x = 1; x() }
//| fn main() -> Int { let x = 1; x() }
