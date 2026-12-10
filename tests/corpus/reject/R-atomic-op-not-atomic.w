// corpus.md §5.K.18 R-atomic-op-not-atomic ❌ W-Type

// `fetch_add(1, 1, SeqCst)`: an atomic operation takes `&Atomic[T]`. Unchecked, ill-formed. (executor mutation pass; kills `check_builtin`'s atomic-op arity `!` deleted and `has_error` `!` deleted) `fetch_add(1, 1, SeqCst)`: an atomic operation takes `&Atomic[T]`, not an `Int` (W-Type).
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
fn main() -> Int { let a = atomic(0); fetch_add(1, 1, SeqCst) }
