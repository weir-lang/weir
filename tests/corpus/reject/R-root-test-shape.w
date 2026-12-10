// corpus.md §5.G R-root-test-shape ❌ W-Root: a `#[test]` takes no type parameters and no value parameters, returns `Unit` and declares no `requires`, each reported where it is written (decision 1050)
//~ ERROR W-Root @7
//~ ERROR W-Root @9
//~ ERROR W-Root @11
//~ ERROR W-Root @13
#[test]
fn generic<T>() -> Unit { () }
#[test]
fn param(n: Int) -> Unit { () }
#[test]
fn value() -> Int { 1 }
#[test]
fn entry() -> Unit requires 0 < 1 { () }
fn main() -> Unit { () }
