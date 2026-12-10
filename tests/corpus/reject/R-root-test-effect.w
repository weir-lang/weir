// corpus.md §5.G R-root-test-effect ❌ W-Root: a `#[test]` asks for a capability the root does not supply, as `main` may not (decision 1050)
// A test reaches an effect the root lacks (`Clock`, `Random`, a user effect) only by installing a handler for it.
//~ ERROR W-Root @6
effect Get { tail op get() -> Int; }
#[test]
fn t[g: Get]() -> Unit { let n = g.get(); () }
fn main() -> Unit { () }
//| effect Get { tail op get() -> Int; }
//| #[test]
//| fn t[g: Get]() -> Unit { let n = g.get(); () }
