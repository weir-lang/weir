// corpus.md §5.K.24 R-migrate-finally-own-park ❌ R-Conform, R-Bound
// `finally[c]` performs `c.park()` holding `r: Rc[heap] Int`, and `park`'s `linear` clause calls `hop[mv]()`, which suspends on `main`'s `WorkStealing` (decision 13640's executor form): besides the S edge to the gone delimiter (R-Conform), the own capability migrates at S edges, so the suspension holds a non-portable value and `H` needs a portable `mv` (R-Bound, R-Migrate). Unchecked, `park` suspends outside its handler's body (ambient monitor). (kills `src/check/handlers.rs:3080:22: replace |= with &= in Checker<'p>::clause_precheck`, decision 13674)
//~ ERROR R-Conform @8
//~ ERROR R-Bound @9
//~ UNCHECKED violation ambient
effect P { linear op park() -> Unit; }
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
handler H[alloc: Alloc, fr: Free, mv: Io] for P shared { linear park() cont k { hop[mv](); resume k(()) } finally[c] { let r = rc[alloc](1); c.park(); let v = r; destroy v; () } }
fn main[alloc: Alloc, fr: Free]() -> Unit { with mv = WorkStealing { with h = H[alloc, fr, mv] { () } } }
