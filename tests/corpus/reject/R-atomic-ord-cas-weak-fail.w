// corpus.md §5.V R-atomic-ord-cas-weak-fail ❌ R-AtomicOrd
// `compare_exchange_weak` takes `compare_exchange`'s orderings: a failure ordering is not `Release` and not stronger than the success ordering (systems.md §4.2, decision 3883).
//~ ERROR R-AtomicOrd @8
//~ ERROR R-AtomicOrd @9
//~ UNCHECKED ill-formed
fn main() -> Int {
    let a = atomic(0);
    let r1 = compare_exchange_weak(&a, 0, 1, SeqCst, Release);
    let r2 = compare_exchange_weak(&a, 0, 1, Relaxed, SeqCst);
    0
}
