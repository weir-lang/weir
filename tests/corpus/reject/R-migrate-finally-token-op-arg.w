// corpus.md §5.K.13 R-migrate-finally-token-op-arg ❌ R-Migrate: the `finally` of a `G` installed in the moved body performs `h`'s `linear` op `put` with an `Rc` made on the moved strand (decision 13690; review probe k12-finally-token.w)

//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
effect E { linear op put(x: Rc[heap] Int) -> Int; }
handler H[fr: Free[heap]] for E { linear put(x: Rc[heap] Int) cont k { let v = *x; destroy x; resume k(v) } }
effect F { tail op f() -> Int; }
handler G[h: E, al: Alloc[heap]] for F shared { tail f() { 1 } finally { let _ = h.put(rc[al](1)); () } }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with h = H[fr] { with io = WorkStealing { with g = G[h, al] { io.readable(); g.f() } } }
}
