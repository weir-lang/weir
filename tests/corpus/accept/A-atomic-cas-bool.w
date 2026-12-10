// corpus.md §5.K.18 A-atomic-cas-bool ✅ `compare_exchange(&a, 0, 5, SeqCst, SeqCst)` returns `Result<Int, Int>`; `Ok` succeeds and stores 5

// Outcome value 5. (executor mutation pass; kills `check_builtin`'s `"compare_exchange"` arm deleted)
//~ OUTCOME value 5
fn main() -> Int {
    let a = atomic(0);
    match compare_exchange(&a, 0, 5, SeqCst, SeqCst) {
        Ok(_) => atomic_load(&a, SeqCst),
        Err(_) => 0,
    }
}
