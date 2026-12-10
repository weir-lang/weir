// corpus.md §5.V R-atomic-into-inner-borrow ❌ W-Type
// `atomic_into_inner` consumes an owned `Atomic[T]`: through a borrow another holder may still reach the cell, so it takes none (systems.md §4.2, decision 3897).
//~ ERROR W-Type @7
//~ UNCHECKED ill-formed
fn main() -> Int {
    let a = atomic(1);
    let x = atomic_into_inner(&a);
    0
}
