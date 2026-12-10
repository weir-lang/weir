// corpus.md §5.O.8 R-migrate-guard-own-abort-value ❌ R-Migrate

// Decision 12810: the guard is the clause's own, around its `abort(rc[al](7))`: the abort carries that `Rc` to the `with` of `F` across the guard's move (migration monitor).
//~ ERROR R-Migrate @6
effect Fl { fallible op fail() -> Unit; }
handler F[al: Alloc[heap]] for Fl { fallible fail() { abort(rc[al](7)) on_abort { with io = WorkStealing { io.readable() }; } } }
fn main[al: Alloc, fr: Free]() -> Int {
    let r = with e = F[al] { e.fail(); rc[al](0) };
    let v = *r;
    destroy[fr] r;
    v
}
