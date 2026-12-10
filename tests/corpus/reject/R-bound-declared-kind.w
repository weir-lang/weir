// corpus.md §5.P R-bound-declared-kind ❌ W-Type, W-Name, R-UnusedCap

// A declared kind must be the op's declared kind or a stricter one (`park: fallible` is neither for a `once` op; `park: tail` is, R-Conform clause 8), and name an op of the effect (`nope`).
//~ ERROR R-UnusedCap @9
//~ ERROR W-Name @9
//~ ERROR W-Type @8
effect Park { once op park() -> Unit; }
fn h[c: Park { park: fallible }]() -> Unit { c.park() }
fn g[c: Park { nope: tail }]() -> Unit { () }
fn main() -> Int { 1 }
