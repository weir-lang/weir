// corpus.md §5.K.3 A-cont-moved-then-halts ✅ R-Linear

// A `linear` clause moves its continuation into a local and halts at a `terminal` op: nothing returns to drop it, so it is consumed (R-Linear); the Lean model's W₃ refinement excludes it (`ContSyn`), since its `check₂` never reads a `Cont` (`value 1`, or `halt "abort"`).
//~ OUTCOME value 1
effect Park { linear op park() -> Int; }
handler P[t: Process] for Park { linear park() cont k { if coin() { let j = k; t.abort() } else { resume k(1) } } }
fn main[t: Process]() -> Int { with p = P[t] { p.park() } }
