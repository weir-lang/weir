// corpus.md §5.K.168 A-generic-glue-sched-pool-tail-kernel ✅ R-DropRow: glue at a type parameter that suspends by itself, handed a pool whose only capability has no S edge but whose `tail` clause installs a handler and suspends on it: the pool may reach a scheduling point, so its view admits the glue's
// Decision 3600 (T5; fragment seed 5643, decision 2863's shape, reduced): `S`'s glue suspends through `dc`, a scheduling point of its own (`Acts::own`); `g0`'s pool is `w`, an `H1` whose clause suspends on `Now`, so `CapSig::sched` holds and `Unseen::Glue`'s view (`sched ∨ edges.s`) admits it. Inside Kernel W since `KW.check`'s `targDrops` reads the pool's `sched` (before, it read only S edges and reported R-DropRow at the call, so `weir kernel` kept such calls outside, `unseen_glue_view`). R-generic-glue-quiet-pool-kernel is the neighbour with a quiet pool. Value 0.
//~ OUTCOME value 0
effect E1 { once op o10() -> Unit; }
struct S: destruct {} drop[dc: E1] { dc.o10() }
handler Now for E1 { once o10() cont k { resume k(()) } }
fn g0<U0: destruct drops {c1}>[c1: E1](a0: U0) -> Unit { destroy[c1] a0 }
handler H1 for E1 { tail o10() { with w = Now { w.o10() } } }
fn main() -> Int { with w = H1 { g0<S>[w](S {}) }; 0 }
