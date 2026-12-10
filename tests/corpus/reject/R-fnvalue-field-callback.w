// corpus.md §5.M.1 R-fnvalue-field-callback ❌ W-FnValue

// A struct field stores a closure literal; a callback parameter has no summary of its own.
//~ ERROR W-FnValue @6
struct S: forget { f: fn() -> Unit }
fn g(f: fn() -> Unit) -> Unit { let s = S { f: f }; () }
fn main() -> Unit { g(|| -> Unit { () }) }
