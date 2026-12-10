// corpus.md §5.M.1 R-cap-arg-is-value ❌ W-Cap

// A local value in a capability list, and a perform on a local value: values are not capabilities.
//~ ERROR W-Cap @7
//~ UNCHECKED ill-formed
fn f() -> Int { 1 }
fn main() -> Int { let x = 1; x.get(); f() }
