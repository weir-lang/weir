// R-Bound whose place says why (a borrowed field; decision 6193): no second cause is added, though
// `S` is given a stateless exclusive token.
effect Get { tail op get() -> Int; }
effect Log { tail op log() -> Unit; }
handler Plain for Log { tail log() { () } }
handler S[p: Log](r: &Int) for Get shared { tail get() { p.log(); *self.r } }
handler H[g: Get] for Log { tail log() { let x = g.get(); event("l"); () } }
fn run[g: Get portable]() -> Unit {
    with h = H[g] { h.log() }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let c = rc[al](1);
    with p = Plain { with s = S[p](&*c) { run[s]() } };
    destroy c;
    1
}
