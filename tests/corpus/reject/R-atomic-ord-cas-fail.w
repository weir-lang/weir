// corpus.md §5.V R-atomic-ord-cas-fail ❌ R-AtomicOrd
// `compare_exchange` failure ordering cannot be `Release`/`AcqRel` and cannot be stronger than the success ordering (`Relaxed` success with `Acquire` or `SeqCst` failure; R-AtomicOrd, systems.md §4.2).
//~ ERROR R-AtomicOrd @8
//~ ERROR R-AtomicOrd @9
//~ ERROR R-AtomicOrd @10
fn main() -> Int {
    let a = atomic(0);
    let r1 = compare_exchange(&a, 0, 1, SeqCst, Release);
    let r2 = compare_exchange(&a, 0, 1, SeqCst, AcqRel);
    let r3 = compare_exchange(&a, 0, 1, Relaxed, Acquire);
    0
}
