// corpus.md §5.K.13 R-migrate-given-token-op-arg ❌ R-Migrate: a handler `G` installed in the moved body is given `h`, and its clause performs `h.put` with an `Rc` made on the moved strand, which crosses to `H`'s clause on its `with`'s thread (decision 13690; review probe k9-handler-capparam-inside.w)

//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
effect E { once op put(x: Rc[heap] Int) -> Int; }
handler H[fr: Free[heap]] for E { once put(x: Rc[heap] Int) cont k { let v = *x; destroy x; resume k(v) } }
effect F { once op f() -> Int; }
handler G[h: E, al: Alloc[heap]] for F shared { once f() cont k { let v = h.put(rc[al](1)) on_abort { cancel k }; resume k(v) } }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with h = H[fr] { with io = WorkStealing { with g = G[h, al] { io.readable(); g.f() } } }
}
