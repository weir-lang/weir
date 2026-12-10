// corpus.md §5.O.7 A-migrate-closure-uncaptured-token ✅ R-Migrate: R-migrate-callee-holds-closure-given-token's neighbour: the closure `both` holds names no token, so `h`, used before the call and in scope at the closure, is no capture of it (decision 13692)
//~ OUTCOME value 3

// `h`'s `put` takes an `Rc`, so a closure capturing `h` held across `f`'s migration would be refused; this one only returns `2`, and a closure's captured tokens are those its body names (`check_closure`). (kills `src/check/calls.rs:2375:36: replace match guard eff.caps.contains(&c.uid) with true in Checker<'p>::check_closure`, decision 13676)
effect E { once op put(x: Rc[heap] Int) -> Int; }
handler H[fr: Free[heap]] for E shared { once put(x: Rc[heap] Int) cont k { let v = *x; destroy x; resume k(v) } }
fn hop[io: Io]() -> Unit { shield { io.readable() } }
fn both(c: fn() -> Int, f: fn() -> Unit) -> Int { f(); c() }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with io = WorkStealing { with h = H[fr] { let n = h.put(rc[al](1)); both(|| -> Int { 2 }, || -> Unit { hop[io]() }) +% n } }
}
