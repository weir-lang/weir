// corpus.md §5.K.12 A-migrate-earlier-argument ✅ R-Edge

// `first(*c, wait())`: `*c` is evaluated before the call and `c` is dead after it (`value 1`). As R-migrate-later-argument with the arguments swapped: `*c` is read before `wait` runs, and `c` is dead after.
//~ OUTCOME value 1
fn wait() -> Unit { with io = WorkStealing { io.readable() } }
fn first(n: Int, u: Unit) -> Int { n }
fn read_free[f: Free](c: Rc[_] Int) -> Int { let v = *c; destroy c; v }
fn main[al: Alloc, fr: Free]() -> Int { let c = rc[al](1); first(read_free[fr](c), wait()) }
