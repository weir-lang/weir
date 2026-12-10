// corpus.md §5.V R-atomic-ord-load-release ❌ R-AtomicOrd
// `atomic_load(&a, Release)` and `atomic_load(&a, AcqRel)`: a load does not admit release orderings (systems.md §4.2, §4.6). Static only.
//~ ERROR R-AtomicOrd @7
//~ ERROR R-AtomicOrd @8
fn main() -> Int {
    let a = atomic(0);
    let x = atomic_load(&a, Release);
    let y = atomic_load(&a, AcqRel);
    x +% y
}
