// corpus.md §5.O.7 R-migrate-callback-held-once ❌ R-Migrate

// As R-migrate-callback-held with `run(|| -> Unit { h.op() })`, where `H`'s `once` clause suspends on `WorkStealing` while it holds the body (R-migrate-through-clause's handler) (migration monitor).
//~ ERROR R-Migrate @9
//~ UNCHECKED violation migration
effect Act { once op op() -> Unit; }
handler H[io: Io] for Act shared { once op() cont k { io.readable() on_abort { cancel k }; resume k(()) } }
fn run[alloc: Alloc, fr: Free](g: fn() -> Unit) -> Int { let r = rc[alloc](1); g() on_abort { destroy r }; let x = *r; destroy r; x }
fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { with h = H[io] { run[alloc, fr](|| -> Unit { h.op() }) } } }
