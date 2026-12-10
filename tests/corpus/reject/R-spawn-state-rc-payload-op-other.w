// corpus.md §5.D.1 R-spawn-state-rc-payload-op-other ❌ R-Spawn: a clause hands another instance's op its state's `Rc` beside a borrow into its payload
// Neighbour of R-spawn-state-rc-payload-beside-handle: the callee is an op of another handler (decision 8266).
//~ ERROR R-Spawn @11
//~ UNCHECKED violation noalias
effect Rn { tail op run() -> Int; }
effect Go { tail op go(a: &Rc[heap] Int, b: &Int) -> Int; }
handler HO for Go {
    tail go(a: &Rc[heap] Int, b: &Int) { let k = *b; let o = replace(&mut (*(*a)), 5); k *% 100 +% *b }
}
handler HP[fr: Free[heap], o: Go](mut h: Rc[heap] Int) for Rn {
    tail run() { o.go(&self.h, &(*self.h)) }
    finally { let a0 = self.h; destroy[fr] a0; }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let v1 = rc[al](1);
    with o = HO { with c = HP[fr, o](v1) { c.run() } }
}
