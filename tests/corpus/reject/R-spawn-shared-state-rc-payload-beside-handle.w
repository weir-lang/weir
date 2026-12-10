// corpus.md §5.D.1 R-spawn-shared-state-rc-payload-beside-handle ❌ R-Spawn: a `shared` clause's non-`mut` `Rc` field beside a borrow into its payload
// Neighbour of R-spawn-state-rc-payload-beside-handle in a `shared` clause, the field not `mut` (decision 8266).
//~ ERROR R-Spawn @12
//~ UNCHECKED violation noalias
fn g(a: &Rc[heap] Int, b: &Int) -> Int {
    let k = *b;
    let o = replace(&mut (*(*a)), 5);
    k *% 100 +% *b
}
effect Rn { tail op run() -> Int; }
handler HP[fr: Free[heap]](h: Rc[heap] Int) for Rn shared {
    tail run() { g(&self.h, &(*self.h)) }
    finally { let a0 = self.h; destroy[fr] a0; }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let v1 = rc[al](1);
    with c = HP[fr](v1) { c.run() }
}
