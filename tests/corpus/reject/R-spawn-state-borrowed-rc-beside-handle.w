// corpus.md §5.D.1 R-spawn-state-borrowed-rc-beside-handle ❌ R-Spawn: the state holds a `&Rc`, handed beside a borrow into its payload
// Neighbour of R-spawn-state-rc-payload-beside-handle: the state's field is a `&Rc[heap] Int`; `*self` reaches `heap` through it (decision 8266).
//~ ERROR R-Spawn @12
//~ UNCHECKED violation noalias
fn g(a: &Rc[heap] Int, b: &Int) -> Int {
    let k = *b;
    let o = replace(&mut (*(*a)), 5);
    k *% 100 +% *b
}
effect Rn { tail op run() -> Int; }
handler HP(h: &Rc[heap] Int) for Rn {
    tail run() { g(self.h, &(**self.h)) }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let v1 = rc[al](1);
    let r = with c = HP(&v1) { c.run() };
    destroy v1;
    r
}
