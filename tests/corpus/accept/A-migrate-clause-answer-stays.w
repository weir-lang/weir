// corpus.md §5.K.13 A-migrate-clause-answer-stays ✅ R-Migrate: a non-`strict` clause performed from a moved `WorkStealing` body runs where its `with` was entered, so the `Rc` the body answers it and the one it answers stay on that thread; `e`'s types are portable (decision 13681; review probe f3-clause-answer.w)

effect E { once op e() -> Unit; }
handler H[al: Alloc portable] for E { once e() cont k { let b = resume k(()); destroy b; rc[al](7) } }
fn hop[h: E]() -> Unit {
    with io = WorkStealing { io.readable(); h.e() }
}
fn main[al: Alloc portable, fr: Free[heap]]() -> Int {
    let r = with h = H[al] { hop[h](); rc[al](1) };
    let v = *r;
    destroy r;
    v
}
