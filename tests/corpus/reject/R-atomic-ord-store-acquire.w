// corpus.md §5.V R-atomic-ord-store-acquire ❌ R-AtomicOrd
// `atomic_store(&a, 1, Acquire)` and `atomic_store(&a, 2, AcqRel)`: a store does not admit acquire orderings (R-AtomicOrd, systems.md §4.2).
//~ ERROR R-AtomicOrd @7
//~ ERROR R-AtomicOrd @8
fn main() -> Int {
    let a = atomic(0);
    atomic_store(&a, 1, Acquire);
    atomic_store(&a, 2, AcqRel);
    atomic_load(&a, SeqCst)
}
