// corpus.md §5.O.7 R-migrate-callee-holds-closure-given-token ❌ R-Migrate: `both` holds its closure argument `c` across its call of `f`, which migrates; `c` captures `g`, whose handler was given `h`, and `h`'s `once` op takes an `Rc` (R-Migrate clauses 11 and 12, decision 13691)
// `both(c, f) { f(); c() }` pins `f` holding `c`. The closure supplied for `c` captures `g`, portable itself, but `G` was given the exclusive `h` whose capturing op `put` takes an `Rc[heap] Int`: after `f` moves the strand, `c()` runs `G`'s clause, which makes an `Rc` on the moved thread for `H`'s clause, still on the first one (migration monitor). (kills `src/check/calls.rs:4760:32` and `:4760:58`, the closure guard in `Checker<'p>::check_fn_call`, decision 13676)
//~ ERROR R-Migrate @12
//~ UNCHECKED violation migration
effect E { once op put(x: Rc[heap] Int) -> Int; }
handler H[fr: Free[heap]] for E { once put(x: Rc[heap] Int) cont k { let v = *x; destroy x; resume k(v) } }
effect F { once op f() -> Int; }
handler G[h: E, al: Alloc[heap]] for F shared { once f() cont k { let v = h.put(rc[al](1)) on_abort { cancel k }; resume k(v) } }
fn hop[io: Io]() -> Unit { shield { io.readable() } }
fn both(c: fn() -> Int, f: fn() -> Unit) -> Int { f(); c() }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with h = H[fr] { with io = WorkStealing { with g = G[h, al] { both(|| -> Int { g.f() }, || -> Unit { hop[io]() }) } } }
}
