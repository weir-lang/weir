// corpus.md §5.K.13 A-migrate-inner-with-token-moves ✅ R-Migrate: `H` is installed inside the `WorkStealing` body, so its `with` moves with the frames and its clause runs on the moved strand: `put`'s `Rc` argument crosses nothing (decision 13690; review probe p6-inner-with.w)

effect E { once op put(x: Rc[heap] Int) -> Int; }
handler H[fr: Free[heap]] for E { once put(x: Rc[heap] Int) cont k { let v = *x; destroy x; resume k(v) } }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with io = WorkStealing { with h = H[fr] { io.readable(); h.put(rc[al](1)) } }
}
