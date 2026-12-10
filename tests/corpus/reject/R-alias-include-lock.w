// corpus.md §5.J R-alias-include-lock ❌ W-Root: a program effect `L2` including the root-only `Lock` takes a user handler, used under `realtime`
// Only the root implements `Lock` (W-Root clause 1), and a handler of an effect including it would serve its capabilities (W-Cap clause 7), so it is one of `Lock`'s too (decision 5424). `with_lock` is charged as `Lock`, which `realtime`'s open names admit, and `Fake`'s clause row is `{}`: no R-Residual, and unchecked the run completes (value 0), so W-Root alone keeps the case (decision 5543).
//~ ERROR W-Root @5
effect L2 : Lock { }
handler Fake for L2 { tail with_lock(m: &Mutex[Int], f: fn(&mut Int) -> Int within edges {A}) { 0 } }
fn g[l: L2](m: &Mutex[Int]) -> Int within realtime { l.with_lock(m, |p: &mut Int| -> Int { *p }) }
fn main() -> Int { let m = mutex(5); with l = Fake { g[l](&m) } }
