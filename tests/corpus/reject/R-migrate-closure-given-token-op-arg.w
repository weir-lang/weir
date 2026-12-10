// corpus.md §5.K.13 R-migrate-closure-given-token-op-arg ❌ R-Migrate: R-migrate-given-token-op-arg with `g.f()` in a closure made before the S edge: the closure captures `g`, whose handler `G` is given `h`, and `h.put`'s `Rc` made on the moved strand crosses to `H`'s clause (decision 13691; review probe m1-closure-given.w)

//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
effect E { once op put(x: Rc[heap] Int) -> Int; }
handler H[fr: Free[heap]] for E { once put(x: Rc[heap] Int) cont k { let v = *x; destroy x; resume k(v) } }
effect F { once op f() -> Int; }
handler G[h: E, al: Alloc[heap]] for F shared { once f() cont k { let v = h.put(rc[al](1)) on_abort { cancel k }; resume k(v) } }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with h = H[fr] { with io = WorkStealing { with g = G[h, al] { let c = || -> Int { g.f() }; io.readable(); c() } } }
}
