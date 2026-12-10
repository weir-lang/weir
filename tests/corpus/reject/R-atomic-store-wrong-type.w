// corpus.md §5.K.33 R-atomic-store-wrong-type ❌ W-Type: `atomic_store` of a `Bool` into an `Atomic[Int]`
// (kills `src/check/builtins.rs:1509:9: replace Checker<'p>::atomic_value with ()`) the value operand of an atomic op is checked against the cell's element.
//~ ERROR W-Type @7
//~ UNCHECKED ill-formed
fn main() -> Int {
    let a = atomic(1);
    atomic_store(&a, true, SeqCst);
    atomic_load(&a, SeqCst)
}
