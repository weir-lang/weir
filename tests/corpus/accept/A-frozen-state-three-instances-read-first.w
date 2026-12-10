// corpus.md §5.S.2 A-frozen-state-three-instances-read-first ✅ value 1: R-frozen-state-three-instances-direct-write with `*p` read before `x = 5`
// The borrow through three instances' states is used before the write and never after: quiet, though it records all three (`Insts` interned).
//~ OUTCOME value 1
effect Get { tail op get() -> &mut Int; }
handler H(mut m: &mut Int) for Get { tail get() { &mut *self.m } }
effect Rd { tail op peek() -> &Int; tail op put() -> &mut Int; }
handler S(mut r: &mut Int) for Rd { tail peek() { &*self.r } tail put() { &mut *self.r } }
fn main() -> Int { let x = 1; with a = H(&mut x) { with b = H(a.get()) { with c = S(b.get()) { let p = c.peek(); let v = *p; x = 5; v } } } }
