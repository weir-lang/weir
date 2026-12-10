// corpus.md §5.K.168 R-generic-glue-quiet-pool-kernel ❌ R-DropRow: as A-generic-glue-sched-pool-tail-kernel with a pool whose `tail` clause reaches no scheduling point: the glue's own suspension is beyond the pool's view
// Decision 3600 (T5): `H1`'s clause does nothing, so `w` has neither an S edge nor `sched`, and `S`'s glue, which suspends by itself, is refused at `g0<S>[w]` (R-TypeBound clause 11, `Unseen::Glue`). No child is pending, so no monitor fires (unchecked: value 0).
//~ ERROR R-DropRow @8
effect E1 { once op o10() -> Unit; }
struct S: destruct {} drop[dc: E1] { dc.o10() }
fn g0<U0: destruct drops {c1}>[c1: E1](a0: U0) -> Unit { destroy[c1] a0 }
handler H1 for E1 { tail o10() { () } }
fn main() -> Int { with w = H1 { g0<S>[w](S {}) }; 0 }
