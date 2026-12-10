// corpus.md §5.K.13 R-migrate-shadowed-capture-given-token ❌ R-Migrate: R-migrate-closure-given-token-op-arg with `g` rebound by `with g = K` before the S edge: the closure's captured `g` is still `G`'s, given `h`, whose `put` takes an `Rc` (decision 13692; review probe n6-shadowed-capture.w)

//~ ERROR R-Migrate @12
//~ UNCHECKED violation migration
effect E { once op put(x: Rc[heap] Int) -> Int; }
handler H[fr: Free[heap]] for E { once put(x: Rc[heap] Int) cont k { let v = *x; destroy x; resume k(v) } }
effect F { once op f() -> Int; }
handler G[h: E, al: Alloc[heap]] for F shared { once f() cont k { let v = h.put(rc[al](1)) on_abort { cancel k }; resume k(v) } }
effect N { tail op n() -> Int; }
handler K for N shared { tail n() { 1 } }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with h = H[fr] { with io = WorkStealing { with g = G[h, al] { let c = || -> Int { g.f() }; with g = K { io.readable(); c() +% g.n() } } } }
}
