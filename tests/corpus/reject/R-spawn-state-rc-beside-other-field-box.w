// corpus.md §5.D.1 R-spawn-state-rc-beside-other-field-box ❌ R-Spawn: the state's `Rc` beside a borrow into another field's `Box`
// Precision cost of decision 8266: the borrow is into another field, which the callee cannot write, but `*self` reaches every field's regions, so R-Spawn rejects it. No monitor fires: the program is safe (docs/research/pair-handle-kernel.md §6 N, a node per field, would keep it).
//~ ERROR R-Spawn @11
fn g(a: &Rc[heap] Int, b: &Int) -> Int {
    let k = *b;
    let o = replace(&mut (*(*a)), 5);
    k *% 100 +% *b
}
effect Rn { tail op run() -> Int; }
handler HP[fr: Free[heap]](mut h: Rc[heap] Int, mut r: Box[heap] Int) for Rn {
    tail run() { g(&self.h, &(*self.r)) }
    finally { let a0 = self.h; destroy[fr] a0; let a1 = self.r; destroy[fr] a1; }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let v1 = rc[al](1);
    let b = new[al] (3);
    with c = HP[fr](v1, b) { c.run() }
}
