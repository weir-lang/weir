// corpus.md §5.K.13 A-migrate-inner-with-token-moves-callee ✅ R-Migrate: A-migrate-inner-with-token-moves with the S edge in a callee `wait[io]()` (decision 13690; review probe p8-inner-with-callee.w)

effect E { once op put(x: Rc[heap] Int) -> Int; }
handler H[fr: Free[heap]] for E { once put(x: Rc[heap] Int) cont k { let v = *x; destroy x; resume k(v) } }
fn wait[io: Io]() -> Unit { io.readable() }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with io = WorkStealing { with h = H[fr] { wait[io](); h.put(rc[al](1)) } }
}
