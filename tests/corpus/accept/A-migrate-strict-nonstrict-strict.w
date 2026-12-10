// corpus.md §5.K.13 A-migrate-strict-nonstrict-strict ✅ R-Migrate: a `strict` resume inside a non-`strict` `H` inside a `strict` one: `x`, made after the outer move, is read after `H`'s `with` on the thread it was made on (decision 13680; review probe d1-triple.w)

effect E { once op e() -> Unit; }
handler H for E { once e() cont k { resume k(()) } }
fn inner[h: E]() -> Unit { with io = WorkStealing { io.readable(); h.e() } }
fn mid[o: Io, al: Alloc portable]() -> Int {
    o.readable();
    let x = rc[al](1);
    with h = H { inner[h]() } on_abort { destroy x };
    let v = *x;
    destroy x;
    v
}
fn main[al: Alloc portable]() -> Int {
    with o = WorkStealing { mid[o, al]() }
}
