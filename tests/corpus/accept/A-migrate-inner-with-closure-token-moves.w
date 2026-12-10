// corpus.md §5.K.13 A-migrate-inner-with-closure-token-moves ✅ R-Migrate: A-migrate-inner-with-token-moves with `h.put` in a closure made before the S edge: `H`'s `with` moves with the frames, so the closure's captured `h` is exempt (decision 13691; review probe p9-inner-with-closure.w)

effect E { once op put(x: Rc[heap] Int) -> Int; }
handler H[fr: Free[heap]] for E { once put(x: Rc[heap] Int) cont k { let v = *x; destroy x; resume k(v) } }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with io = WorkStealing { with h = H[fr] { let f = || -> Int { h.put(rc[al](1)) }; io.readable(); f() } }
}
