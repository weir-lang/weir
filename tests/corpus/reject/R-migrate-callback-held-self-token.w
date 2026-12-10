// corpus.md §5.O.7 R-migrate-callback-held-self-token ❌ R-Migrate

// `twice(g)` (`g(); g(); 1`) with `|| -> Unit { e.ping(); io.readable() }`, where `e` is an exclusive receiver. The closure is held across its own first call, and its token may not move. The second call performs on `e` from another thread (migration monitor). As A-migrate-callback-held-self-portable with a closure that also performs on an exclusive receiver: its token may not move, and the second call performs on it from another thread.
//~ ERROR R-Migrate @9
//~ UNCHECKED violation migration
effect E { tail op ping() -> Unit; }
handler H(mut n: Int) for E { tail ping() { self.n = self.n +% 1 } }
fn twice(g: fn() -> Unit) -> Int { g(); g(); 1 }
fn main() -> Int { with e = H(0) { with io = WorkStealing { twice(|| -> Unit { e.ping(); io.readable() }) } } }
