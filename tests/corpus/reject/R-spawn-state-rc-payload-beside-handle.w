// corpus.md §5.D.1 R-spawn-state-rc-payload-beside-handle ❌ R-Spawn: a clause hands a function its state's `Rc` and a borrow into the `Rc`'s payload
// In an exclusive clause, the call `g(&self.h, &(*self.h))`, `g` writing the payload through its `&Rc[heap] Int` and reading it through its `&Int` before and after. `*self`, the node the clause receives for its state, had no type, so the borrow reached no region and R-Spawn clause 15 accepted it; `*self` is now typed by `self`'s fields and reaches `heap` (R-Loan clause 11, decision 8266).
//~ ERROR R-Spawn @12
//~ UNCHECKED violation noalias
fn g(a: &Rc[heap] Int, b: &Int) -> Int {
    let k = *b;
    let o = replace(&mut (*(*a)), 5);
    k *% 100 +% *b
}
effect Rn { tail op run() -> Int; }
handler HP[fr: Free[heap]](mut h: Rc[heap] Int) for Rn {
    tail run() { g(&self.h, &(*self.h)) }
    finally { let a0 = self.h; destroy[fr] a0; }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let v1 = rc[al](1);
    with c = HP[fr](v1) { c.run() }
}
