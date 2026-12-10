// corpus.md §5.D.1 R-spawn-state-rc-clone-beside-payload ❌ R-Spawn: an `rc_clone` of the state's `Rc` beside a borrow into its payload
// Neighbour of R-spawn-state-rc-payload-beside-handle: the handle handed is a clone, a second copy of the one payload (decision 8266).
//~ ERROR R-Spawn @14
//~ UNCHECKED violation noalias
fn g(a: &Rc[heap] Int, b: &Int) -> Int {
    let k = *b;
    let o = replace(&mut (*(*a)), 5);
    k *% 100 +% *b
}
effect Rn { tail op run() -> Int; }
handler HP[fr: Free[heap]](mut h: Rc[heap] Int) for Rn {
    tail run() {
        let y = rc_clone(&self.h);
        let r = g(&y, &(*self.h));
        destroy[fr] y;
        r
    }
    finally { let a0 = self.h; destroy[fr] a0; }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let v1 = rc[al](1);
    with c = HP[fr](v1) { c.run() }
}
