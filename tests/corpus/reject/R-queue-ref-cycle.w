// corpus.md §5.L.2 R-queue-ref-cycle ❌ W-Type, R-Loan

// `a` refers to itself; following it to a queue never ends, and each hop costs fuel (inconclusive, not a hang). `pop` of a non-queue has no continuation type, so `k` adds no R-Linear (decision 79). The store `a = b` ends `b`'s loan of `a`, which the stored value then holds, so `pop(a)` is R-Loan too (decision 10791).
//~ ERROR R-Loan @7
//~ ERROR W-Type @7
//~ UNCHECKED inconclusive fuel
fn main() -> Int { let a = 0; let b = &a; a = b; let k = pop(a); 1 }
//| let a = 0; let b = &a; a = b; let k = pop(a);
