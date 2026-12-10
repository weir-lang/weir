// corpus.md §5.V R-atomic-ord-not-const ❌ W-Type
// An atomic ordering must be a compile-time constant variant (`Relaxed`..`SeqCst`), not a runtime variable (systems.md §4.2).
//~ ERROR W-Type @7
fn main() -> Int {
    let a = atomic(0);
    let ord = SeqCst;
    atomic_load(&a, ord)
}
