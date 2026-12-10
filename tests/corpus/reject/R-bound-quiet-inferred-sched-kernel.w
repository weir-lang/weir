// corpus.md §5.K.17 R-bound-quiet-inferred-sched-kernel ❌ R-Bound: as R-bound-quiet-sched-instance-kernel through a non-`pub` caller, whose parameter inference narrows to `quiet`
// Decision 3600 (T3): `fq` hands `m` to `hq`'s `quiet` parameter, so the failure there is blamed on `m`'s `quiet` component (`CapInfo::cause`) and inference bounds `m` by it; `main` then supplies `HS`, whose clause suspends on a handler it installs, and R-Bound is at `fq[m]`. No child is pending (unchecked: value ()).
//~ ERROR R-Bound @10
effect P { once op pause() -> Unit; }
handler Now for P { once pause() cont k { resume k(()) } }
effect Qg { tail op go() -> Unit; }
handler HS for Qg { tail go() { with w = Now { w.pause() } } }
pub fn hq[c: Qg quiet]() -> Unit { c.go() }
fn fq[m: Qg]() -> Unit { hq[m]() }
fn main() -> Unit { with m = HS { fq[m]() } }
