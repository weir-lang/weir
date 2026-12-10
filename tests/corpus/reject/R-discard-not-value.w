// corpus.md §5.M.1 R-discard-not-value ❌ W-Name

// `discard` and `destroy` name a value in scope: not a capability, not an unknown name.
//~ ERROR W-Name @6
//~ UNCHECKED ill-formed
fn main() -> Unit { discard t; discard zz; destroy t }
