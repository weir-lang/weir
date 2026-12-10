// corpus.md §5.L.18 R-root-unknown-effect ❌ W-Root

// `main` asks for a capability the root does not supply (no ambient authority).
//~ ERROR W-Root @7
//~ UNCHECKED ill-formed
effect Get { tail op get() -> Int; }
fn main[g: Get]() -> Int { g.get() }
//| effect Get { tail op get() -> Int; }
//| fn main[g: Get]() -> Int { g.get() }
