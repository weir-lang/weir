// corpus.md §5.P A-bound-migrate-event-blame ✅ `fn f[y: E]() -> Unit { y.op(); y.op() }` holds `y` across its own op

// the R-Migrate failure's event fact is the migration point (`y`'s `any`), its state fact the non-portable token (`y`'s `shared`). The event fact is blamed, so `f` infers `any` alone and an exclusive handler satisfies it. Value `()`, trace `op, op` (decision 126).
//~ OUTCOME value ()
//~ TRACE op, op
effect E { tail op op() -> Unit; }
handler H for E { tail op() { event("op") } }
fn f[y: E]() -> Unit { y.op(); y.op() }
fn main() -> Unit { with h = H { f[h]() } }
