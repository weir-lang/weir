// corpus.md §5.L.18 R-main-value-param ❌ W-Root

// `main` takes only capability parameters: the root supplies no values.
//~ ERROR W-Root @6
//~ UNCHECKED ill-formed
fn main(x: Int) -> Int { x }
//| fn main(x: Int) -> Int { x }
