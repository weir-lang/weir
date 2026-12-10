// corpus.md §5.K.18 R-atomic-arg-not-int ❌ W-Type

// `atomic("s")`: an `Atomic[T]` starts from an integer or `Bool`. Unchecked, ill-formed. (executor mutation pass; kills `check_builtin`'s `atomic` arity `!` deleted)
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
fn main() -> Int { let a = atomic("s"); atomic_load(&a, SeqCst) }
