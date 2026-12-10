// corpus.md §5.V R-atomic-bool-fetch-add ❌ W-Type
// `fetch_add` and `fetch_sub` require an integer `Atomic[T]`, not `Atomic[Bool]` (systems.md §4.2).
//~ ERROR W-Type @7
//~ UNCHECKED ill-formed
fn main() -> Bool {
    let a = atomic(true);
    fetch_add(&a, true, SeqCst)
}
