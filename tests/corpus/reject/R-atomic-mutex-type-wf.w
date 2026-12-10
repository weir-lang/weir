// corpus.md §5.V R-atomic-mutex-type-wf ❌ W-Type
// `Atomic[Str]` (non-integer/non-`Bool` element) and `Mutex[Pin]` (`fix` element) are ill-formed written types (W-Type, systems.md §4.2, §5.3).
//~ ERROR W-Type @6
//~ ERROR W-Type @7
struct Pin: forget fix { n: Int }
fn bad_atomic(a: &Atomic[Str]) -> Unit { () }
fn bad_mutex(m: &Mutex[Pin]) -> Unit { () }
fn main() -> Int { 0 }
