// corpus.md §5.R.6 A-kind-linear-tail-clause ✅ R-Conform, R-Bound: a `linear` op implemented at `tail` (the kind it declares, stricter) is supplied to a `linear` bound

effect Park { linear op park() -> Unit; }
handler Quiet for Park { tail park() { event("park") } }
fn wait[p: Park { park: linear }]() -> Unit { p.park() }
fn main() -> Int { with p = Quiet { wait[p](); 1 } }
