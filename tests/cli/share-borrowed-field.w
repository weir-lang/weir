// R-Bound: the supplied `shared` handler's field borrows an `Rc` (decision 6181): no `shared` fix.
effect Get { tail op get() -> Int; }
effect Log { tail op log() -> Unit; }
handler S(r: &Int) for Get shared { tail get() { *self.r } }
handler H[g: Get] for Log { tail log() { let x = g.get(); event("l"); () } }
fn run[g: Get portable]() -> Unit {
    with h = H[g] { h.log() }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let c = rc[al](1);
    with s = S(&*c) { run[s]() };
    destroy c;
    1
}
