// corpus.md §5.K.207 A-closure-in-closure-may-abort ✅ a closure's own closure performs on an instance around both, and may abort
// The abort leaves the outer closure's body, so its locals end before the instance does. (decision 16727).
//~ OUTCOME value 1
fn main() -> Int { with io = WorkStealing { let g = || -> Unit { let h = || -> Unit { io.readable() }; h() }; g(); 1 } }
