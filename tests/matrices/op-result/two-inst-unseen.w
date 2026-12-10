effect Get { tail op get() -> &mut Int; }
handler H(mut m: &mut Int) for Get { tail get() { &mut *self.m } }
effect Rd { tail op peek() -> &Int; tail op put() -> &mut Int; }
handler S(mut r: &mut Int) for Rd { tail peek() { &*self.r } tail put() { &mut *self.r } }
fn main() -> Int { let x = 1; with h = H(&mut x) { with g = S(h.get()) { let w = g.put(); let p = g.peek(); *w = 5; *p } } }
