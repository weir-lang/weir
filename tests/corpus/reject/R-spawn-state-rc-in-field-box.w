// corpus.md §5.D.1 R-spawn-state-rc-in-field-box ❌ R-Spawn: the `Rc` in a `Box` in a struct field of the state, beside a borrow into its payload
// Neighbour of R-spawn-state-rc-payload-beside-handle: `*self` reaches `heap` through a struct field and a `Box` (decision 8266).
//~ ERROR R-Spawn @13
//~ UNCHECKED violation noalias
fn g(a: &Rc[heap] Int, b: &Int) -> Int {
    let k = *b;
    let o = replace(&mut (*(*a)), 5);
    k *% 100 +% *b
}
effect Rn { tail op run() -> Int; }
struct S: destruct { f: Box[heap] Rc[heap] Int }
handler HP[fr: Free[heap]](mut h: S) for Rn {
    tail run() { g(&(*self.h.f), &(*(*self.h.f))) }
    finally { let a0 = self.h; destroy[fr] a0; }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let v1 = rc[al](1);
    let b = new[al] (v1);
    with c = HP[fr](S { f: b }) { c.run() }
}
