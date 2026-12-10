// corpus.md §5.K.4 R-cap-param-unknown-effect ❌ W-Name A capability parameter must name a declared effect


//~ ERROR W-Name @5
fn f[x: Nope]() -> Unit { () }
fn main() -> Unit { () }
//| fn f[x: Nope]() -> Unit { () }
//| fn main() -> Unit { () }
