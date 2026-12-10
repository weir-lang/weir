// corpus.md §5.O.5 A-migrate-generic-glue-drops-cap ✅ R-migrate-generic-glue-callee-holds's neighbour: the glue moves the task by itself, and the capability `T`'s `drops` bound hands the destroy may migrate, so the generic body counts `destroy t` as a migration point and holds nothing across it
// Decision 2360 (kills `unseen_act`'s `!` deletion and its `migrates || migrates_inline` mutated to `&&`, decision 2340): `m` is `Hop`'s `strict` token, whose `linear` clause may suspend and migrate (`CapSig::migrates`) but runs nothing inline, so R-TypeBound clause 11 admits `D`, whose glue installs `WorkStealing` (value 1, trace `hop`; the executor may cancel the glue's task instead).
//~ OUTCOME value 1
//~ OUTCOMES value 1 | halt "the executor cancelled the task"
//~ TRACE hop
effect Mv { linear op hop() -> Unit; }
handler Hop for Mv shared strict { linear hop() cont k { event("hop"); migrate(); resume k(()) } }
struct D: destruct {} drop { with w = WorkStealing { w.readable() } }
pub fn f<T: portable drops {m}>[m: Mv portable migrates](t: T) -> Int { m.hop(); destroy t; 1 }
fn main() -> Int { with m = Hop { f<D>[m](D {}) } }
