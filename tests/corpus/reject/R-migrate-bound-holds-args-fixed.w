// corpus.md §5.K.33 R-migrate-bound-holds-args-fixed ❌ R-Bound: a handler whose clause holds its borrow argument across its own migration has a fixed migration, which narrowing a Δ_inst capability that migrates another clause does not remove
// (kills `src/check/withfacts.rs:264:40: replace && with || in Checker<'p>::site_precheck`) `D`'s `die` holds `r` across a `WorkStealing` it installs itself (`holds_args` only, no `pins_args`), and its `step` migrates inline through `h.hop()`. `D[pr, h]`'s migration is then `Fixed` or `h: any`; without `pinned` it would be `h: any` alone, and `g` would infer `h: any`, which `main`'s `M` breaks, a constraint that removes nothing. Unchecked, `*r` reads the `Rc` on another thread.
//~ ERROR R-Bound @10
struct P: forget { v: Int }
effect Die { terminal op die(r: &Int) -> !; tail op step() -> Unit; }
effect Hop { tail op hop() -> Unit; }
handler M for Hop shared { tail hop() { with w = WorkStealing { w.readable() } } }
handler D[pr: Process, h: Hop] for Die shared { terminal die(r: &Int) { with w = WorkStealing { w.readable() }; let x = *r; pr.abort() } tail step() { h.hop() } }
fn f[d: Die, alloc: Alloc]() -> Int { let c = rc[alloc](P { v: 1 }); d.die(&(*c).v) }
fn g[pr: Process, h: Hop, alloc: Alloc]() -> Int { with d = D[pr, h] { f[d, alloc]() } }
fn main[pr: Process, alloc: Alloc]() -> Int { with h = M { g[pr, h, alloc]() } }
