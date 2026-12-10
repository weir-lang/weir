// R-Migrate on `h`, whose handler has no fields and is given `s`, whose field borrows `c` (decision
// 6181): the borrow is named through the given token.
effect Get { tail op get() -> Int; }
effect Log { tail op log() -> Unit; }
handler S(r: &Int) for Get shared { tail get() { *self.r } }
handler H[g: Get] for Log { tail log() { let x = g.get(); event("l"); () } }
fn main[al: Alloc, fr: Free]() -> Int {
    let c = rc[al](1);
    with s = S(&*c) {
        with h = H[s] {
            with io = WorkStealing { io.readable(); h.log() };
            ()
        }
    };
    destroy c;
    1
}
