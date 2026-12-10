// R-Migrate on `h`, given `s`, whose field borrows `c` (decision 6193): the given token is named,
// not `s2`, which borrows `c` too (outermost, so met first) but is not given to `h`.
effect Get { tail op get() -> Int; }
effect Log { tail op log() -> Unit; }
handler S(r: &Int) for Get shared { tail get() { *self.r } }
handler H[g: Get] for Log { tail log() { let x = g.get(); event("l"); () } }
fn main[al: Alloc, fr: Free]() -> Int {
    let c = rc[al](1);
    with s2 = S(&*c) {
        with s = S(&*c) {
            with h = H[s] {
                with io = WorkStealing { io.readable(); h.log(); let y = s2.get(); () }
            }
        }
    };
    destroy c;
    1
}
