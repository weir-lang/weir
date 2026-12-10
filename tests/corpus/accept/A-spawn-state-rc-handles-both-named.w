// corpus.md §5.D.1 A-spawn-state-rc-handles-both-named ✅ R-Spawn: the state's `Rc` handed twice to parameters that both name `heap`
// Neighbour of R-spawn-state-rc-payload-beside-handle: `g(&self.h, &self.h)` to `g(a: &Rc[heap] Int, b: &Rc[heap] Int)`; both types name the region, R-Spawn clause 15's exemption (decision 8266).
//~ OUTCOME value 105
fn g(a: &Rc[heap] Int, b: &Rc[heap] Int) -> Int {
    let k = *(*b);
    let o = replace(&mut (*(*a)), 5);
    k *% 100 +% *(*b)
}
effect Rn { tail op run() -> Int; }
handler HP[fr: Free[heap]](mut h: Rc[heap] Int) for Rn {
    tail run() { g(&self.h, &self.h) }
    finally { let a0 = self.h; destroy[fr] a0; }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let v1 = rc[al](1);
    with c = HP[fr](v1) { c.run() }
}
