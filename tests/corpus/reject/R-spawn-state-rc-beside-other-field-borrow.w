// corpus.md §5.D.1 R-spawn-state-rc-beside-other-field-borrow ❌ R-Spawn: the state's `Rc` beside a borrow through another field's `&`
// Precision cost of decision 8266, as R-spawn-state-rc-beside-other-field-box: `&*self.r` of another field beside `&self.h`. No monitor fires: the program is safe (docs/research/pair-handle-kernel.md §6 N).
//~ ERROR R-Spawn @11
fn g(a: &Rc[heap] Int, b: &Int) -> Int {
    let k = *b;
    let o = replace(&mut (*(*a)), 5);
    k *% 100 +% *b
}
effect Rn { tail op run() -> Int; }
handler HP[fr: Free[heap]](mut h: Rc[heap] Int, r: &Int) for Rn {
    tail run() { g(&self.h, &(*self.r)) }
    finally { let a0 = self.h; destroy[fr] a0; }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let n = 3;
    let v1 = rc[al](1);
    with c = HP[fr](v1, &n) { c.run() }
}
