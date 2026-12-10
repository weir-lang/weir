// corpus.md §5.K.3 A-once-cancel-after-diverge ✅ R-Conform

// A `once` clause's `cancel` after a `terminal` op is dead code: weir checks it in dead flow, so the `with` keeps its `Int` answer; the Lean model's `check₂` asks every clause that may cancel for a `()` answer (`cancels`, syntactic), so the W₃ refinement excludes it (`CancelLive`) (`value 1`, or `halt "abort"`).
//~ OUTCOME value 1
effect Park { once op park() -> Int; }
handler P[t: Process] for Park { once park() cont k { if coin() { t.abort(); cancel k } else { resume k(1) } } }
fn main[t: Process]() -> Int { with p = P[t] { p.park() } }
