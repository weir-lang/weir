// corpus.md §5.K.13 R-migrate-finally-given-token-op-arg ❌ R-Migrate: a `finally` pending across the S edge performs `g1.f()`, and `g1`'s handler is given `h`, whose `linear` op `put` takes an `Rc` made on the moved strand (decision 13691; review probe m3-finally-given.w)

//~ ERROR R-Migrate @12
//~ UNCHECKED violation migration
effect E { linear op put(x: Rc[heap] Int) -> Int; }
handler H[fr: Free[heap]] for E { linear put(x: Rc[heap] Int) cont k { let v = *x; destroy x; resume k(v) } }
effect F { linear op f() -> Int; }
handler G1[h: E, al: Alloc[heap]] for F shared { linear f() cont k { let v = h.put(rc[al](1)); resume k(v) } }
effect N { tail op n() -> Int; }
handler G[g1: F] for N shared { tail n() { 1 } finally { let _ = g1.f(); () } }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with h = H[fr] { with io = WorkStealing { with g1 = G1[h, al] { with g = G[g1] { io.readable(); 5 } } } }
}
