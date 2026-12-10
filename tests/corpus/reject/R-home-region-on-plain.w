// corpus.md §5.K.6 R-home-region-on-plain ❌ W-Type

// A struct without home-relative fields takes no region. Declared signatures are well-formed-checked even when unreachable (decision 29). `P` has no home-relative fields, so it takes no region, even in a signature nothing calls.
//~ ERROR W-Type @6
struct P: forget { x: Int }
fn f(p: P[_]) -> Int { 0 }
fn main() -> Int { 0 }
//| fn f(p: P[_]) -> Int { 0 }
