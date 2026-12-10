// corpus.md §5.D.1 A-spawn-state-rc-payload-two-readers ✅ R-Spawn: two borrows into the state's `Rc` payload, no writer
// Neighbour of R-spawn-state-rc-payload-beside-handle: nothing is written, so clause 15 has nothing to refuse (decision 8266).
//~ OUTCOME value 2
fn g(a: &Int, b: &Int) -> Int { *a +% *b }
effect Rn { tail op run() -> Int; }
handler HP[fr: Free[heap]](mut h: Rc[heap] Int) for Rn {
    tail run() { g(&(*self.h), &(*self.h)) }
    finally { let a0 = self.h; destroy[fr] a0; }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let v1 = rc[al](1);
    with c = HP[fr](v1) { c.run() }
}
