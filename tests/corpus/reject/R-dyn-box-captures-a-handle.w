// corpus.md §5.K.208 R-dyn-box-captures-a-handle ❌ R-Dyn: the boxed closure captures a handle into the arena that `mk` ends, and the box's type names no region
// Found by breaking the self-hosted check: without what `is_plain` (closure.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Dyn @6
//~ UNCHECKED violation region-liveness
struct K: forget copy { v: Int }
fn mk[al: Alloc]() -> Box[_] dyn fn() -> Int { let a = arena[al](); let y = alloc_ref(a, K { v: 3 }); dyn[al] || -> Int { y.v } }
fn main[al: Alloc, fr: Free]() -> Int { let d = mk[al](); let v = d(); destroy[fr] d; v }
