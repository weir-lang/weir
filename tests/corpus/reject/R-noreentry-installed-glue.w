// corpus.md §5.L.5 R-noreentry-installed-glue ❌ R-NoReentry: a function destroys, itself or through a generic callee, a struct whose glue hands `c.p` a closure performing on `g`, supplying for `g` a handler it installs over its parameter `d`, and `main` supplies one instance for `c` and `d` (decision 16510)
// The destruction exports the glue's pair of all that entering `x` enters (clause 7).
//~ ERROR R-NoReentry @15
//~ ERROR R-NoReentry @16
//~ UNCHECKED violation receiver-loan
effect P { tail op p(f: fn() -> Int) -> Int; tail op q() -> Int; }
handler HP(mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail q() { self.n = self.n +% 10; self.n } }
effect G { tail op g() -> Int; }
handler Fw[o: P] for G { tail g() { o.q() } }
struct D: destruct { x: Int } drop[c: P, g: G] { let v = c.p(|| -> Int { g.g() }); }
fn kill<T: drops {c, g}>[c: P, g: G](x: T) -> Unit { destroy x }
fn named[c: P, d: P]() -> Unit { with x = Fw[d] { let v = D { x: 1 }; destroy[c, x] v } }
fn pooled[c: P, d: P]() -> Unit { with x = Fw[d] { kill<D>[c, x](D { x: 1 }) } }
fn main() -> Unit { with a = HP(0) {
    named[a, a]();
    pooled[a, a]()
} }
