// corpus.md §5.G A-extern-row-helper-realtime-admits ✅ a `realtime` function calls a helper that calls an extern whose declared row `{ Signal }` is within `realtime` (decision 671)
// The extern's declared atoms reach `via` through `helper` (R-NoAmbient clause 1), and `realtime` admits `Signal`.
//~ OUTCOME value 1
extern "C" fn tick_c(a: Int) -> Int with { Signal } { a }
fn helper(x: Int) -> Int { tick_c(x) }
fn via() -> Int within realtime { helper(1) }
fn main() -> Int { via() }
//| extern "C" fn tick_c(a: Int) -> Int with { Signal } { a }
//| fn helper(x: Int) -> Int { tick_c(x) }
//| fn via() -> Int within realtime { helper(1) }
//| fn main() -> Int { via() }
