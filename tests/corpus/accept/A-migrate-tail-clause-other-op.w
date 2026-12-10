// corpus.md §5.O.5 A-migrate-tail-clause-other-op ✅ As R-migrate-tail-clause with a second op `tail u() { 1 }`, and only `h.u()` performed while `r` is live

// migration is per op. Value 2. As R-migrate-tail-clause, performing only `u`, whose clause does not migrate: migration is per op.
//~ OUTCOME value 2
effect T { tail op t() -> Unit; tail op u() -> Int; }
handler H for T shared { tail t() { with io = WorkStealing { io.readable() } } tail u() { 1 } }
fn main[alloc: Alloc, fr: Free]() -> Int { with h = H { let r = rc[alloc](1); let x = h.u(); let s = *r +% x; destroy r; s } }
