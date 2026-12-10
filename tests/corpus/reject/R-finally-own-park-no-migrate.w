// corpus.md §5.K.24 R-finally-own-park-no-migrate ❌ R-Conform
// R-migrate-finally-own-park's neighbour: `park`'s clause does not move the task, so the own capability does not migrate at S edges and holding `r: Rc[heap] Int` across `c.park()` is not R-Migrate; only the S edge to the gone delimiter is reported. Unchecked, ambient monitor. (kills `src/check/handlers.rs:1806:30: replace && with || in Checker<'p>::clause_precheck`)
//~ ERROR R-Conform @6
//~ UNCHECKED violation ambient
effect P { linear op park() -> Unit; }
handler H[al: Alloc, fr: Free] for P { linear park() cont k { resume k(()) } finally[c] { let r = rc[al](1); c.park(); destroy r; () } }
fn main[al: Alloc, fr: Free]() -> Unit { with h = H[al, fr] { () } }
