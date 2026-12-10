// corpus.md §5.K.2 R-rt-diverge ❌ R-Residual

// Unbounded recursion performs `diverge`, which `realtime` excludes. Run without the checker, it exhausts the call-depth limit (inconclusive).
//~ ERROR R-Residual @6
//~ UNCHECKED inconclusive depth
fn spin() -> Int within realtime { spin() +% 1 }
fn main() -> Int { spin() }
//| fn spin() -> Int within realtime { spin() + 1 }
