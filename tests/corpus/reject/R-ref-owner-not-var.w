// corpus.md §5.M.1 R-ref-owner-not-var ❌ W-Type

// `leak_ref` names its region owner directly.
//~ ERROR W-Type @7
//~ UNCHECKED ill-formed
struct P: forget { x: Int }
fn main() -> Unit { let s = leak_ref(1, P { x: 1 }); () }
