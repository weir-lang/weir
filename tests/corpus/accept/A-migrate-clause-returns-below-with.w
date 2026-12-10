// corpus.md §5.K.13 A-migrate-clause-returns-below-with ✅ R-Migrate: a clause performed from a `WorkStealing` body that moved runs where its `with` was entered, and the code after that `with` reads an `Rc` made before it on that thread: nothing below the `with` moved (decision 13680; review probe a1.w)

effect E { once op e() -> Unit; }
handler H for E { once e() cont k { resume k(()) } }
fn hop[h: E]() -> Unit {
    with io = WorkStealing { io.readable(); h.e() }
}
fn main[al: Alloc]() -> Int {
    let r = rc[al](1);
    with h = H { hop[h]() };
    let v = *r;
    destroy r;
    v
}
