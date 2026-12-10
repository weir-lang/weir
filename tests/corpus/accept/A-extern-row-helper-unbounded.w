// corpus.md §5.G A-extern-row-helper-unbounded ✅ an unlimited function calls an extern with declared row `{ Alloc }` through a helper (decision 671)
// Code with no alias may perform the extern's declared atoms (R-Residual reads only a declared limit); each caller's row has `Alloc` (R-NoAmbient clause 1) and `weir interface` prints `performs with no capability: Alloc` on each.
//~ OUTCOME value 1
extern "C" fn grow_c(a: Int) -> Int with { Alloc } { a }
fn helper(x: Int) -> Int { grow_c(x) }
fn run() -> Int { helper(1) }
fn main() -> Int { run() }
//| extern "C" fn grow_c(a: Int) -> Int with { Alloc } { a }
//| fn helper(x: Int) -> Int { grow_c(x) }
//| fn run() -> Int { helper(1) }
//| fn main() -> Int { run() }
