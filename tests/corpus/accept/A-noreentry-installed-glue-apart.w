// corpus.md §5.L.5 A-noreentry-installed-glue-apart ✅ R-NoReentry: R-noreentry-installed-glue's neighbour whose `main` supplies two instances (decision 16510)
//~ OUTCOME value ()
effect P { tail op p(f: fn() -> Int) -> Int; tail op q() -> Int; }
handler HP(mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail q() { self.n = self.n +% 10; self.n } }
effect G { tail op g() -> Int; }
handler Fw[o: P] for G { tail g() { o.q() } }
struct D: destruct { x: Int } drop[c: P, g: G] { let v = c.p(|| -> Int { g.g() }); }
fn kill<T: drops {c, g}>[c: P, g: G](x: T) -> Unit { destroy x }
fn named[c: P, d: P]() -> Unit { with x = Fw[d] { let v = D { x: 1 }; destroy[c, x] v } }
fn pooled[c: P, d: P]() -> Unit { with x = Fw[d] { kill<D>[c, x](D { x: 1 }) } }
fn main() -> Unit { with a = HP(0) { with b = HP(0) { named[a, b](); pooled[a, b]() } } }
