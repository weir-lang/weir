// corpus.md §5.D.1 R-spawn-state-rc-two-fields ❌ R-Spawn: a second field's copy of the `Rc` beside a borrow into the first's payload
// Neighbour of R-spawn-state-rc-payload-beside-handle: two fields hold copies of one `Rc` (decision 8266).
//~ ERROR R-Spawn @12
//~ UNCHECKED violation noalias
fn g(a: &Rc[heap] Int, b: &Int) -> Int {
    let k = *b;
    let o = replace(&mut (*(*a)), 5);
    k *% 100 +% *b
}
effect Rn { tail op run() -> Int; }
handler HP[fr: Free[heap]](mut h: Rc[heap] Int, mut j: Rc[heap] Int) for Rn {
    tail run() { g(&self.j, &(*self.h)) }
    finally { let a0 = self.h; destroy[fr] a0; let a1 = self.j; destroy[fr] a1; }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let v1 = rc[al](1);
    let v2 = rc_clone(&v1);
    with c = HP[fr](v1, v2) { c.run() }
}
