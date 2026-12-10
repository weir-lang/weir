// corpus.md §5.K.19 A-atomic-store-cas ✅ `atomic_store` sets 2; `compare_exchange(&a, 2, 5, SeqCst, SeqCst)` succeeds, `compare_exchange(&a, 2, 7, SeqCst, SeqCst)` then fails

// --- case ---
// Outcome value 5. (executor mutation pass; kills `atomic_op`'s `atomic_store` arm deleted, its `compare_exchange` guard → `true`/`false` and `==` → `!=`)
//~ OUTCOME value 5
//~ EVERY value 5
fn main() -> Int {
    let a = atomic(1);
    atomic_store(&a, 2, SeqCst);
    let x = compare_exchange(&a, 2, 5, SeqCst, SeqCst);
    let y = compare_exchange(&a, 2, 7, SeqCst, SeqCst);
    match x {
        Ok(_) => match y {
            Ok(_) => 100 +% atomic_load(&a, SeqCst),
            Err(_) => atomic_load(&a, SeqCst),
        },
        Err(_) => 200 +% atomic_load(&a, SeqCst),
    }
}
