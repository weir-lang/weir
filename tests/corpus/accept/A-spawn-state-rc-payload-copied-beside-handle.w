// corpus.md §5.D.1 A-spawn-state-rc-payload-copied-beside-handle ✅ R-Spawn: the state's `Rc` beside its payload copied out
// Neighbour of R-spawn-state-rc-payload-beside-handle: `g(&self.h, *self.h)` hands a copy, no borrow (decision 8266).
//~ OUTCOME value 105
fn g(a: &Rc[heap] Int, b: Int) -> Int {
    let o = replace(&mut (*(*a)), 5);
    b *% 100 +% *(*a)
}
effect Rn { tail op run() -> Int; }
handler HP[fr: Free[heap]](mut h: Rc[heap] Int) for Rn {
    tail run() { g(&self.h, *self.h) }
    finally { let a0 = self.h; destroy[fr] a0; }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let v1 = rc[al](1);
    with c = HP[fr](v1) { c.run() }
}
