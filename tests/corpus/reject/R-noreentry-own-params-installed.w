// corpus.md §5.J R-noreentry-own-params-installed ❌ R-NoReentry: a closure handed on calls a function that hands `c.p` a closure entering a handler the closure installs over its other capability parameter, and its holder supplies one instance for both (decision 16510)
// The pair is of all that entering `x` enters: `d` too, which with `c` is what the holder supplies (clause 9). Unchecked, `q` runs while `p` holds `&mut self.n`.
//~ ERROR R-NoReentry @13
//~ UNCHECKED violation receiver-loan
// --- shared setup ---
effect P { tail op p(f: fn() -> Int) -> Int; tail op q() -> Int; }
handler HP(mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail q() { self.n = self.n +% 10; self.n } }
effect G { tail op g() -> Int; }
handler Fw[o: P] for G { tail g() { o.q() } }
fn k[c: P, g: G]() -> Int { c.p(|| -> Int { g.g() }) }
fn f[a: P](j: fn[c: P any, d: P any]() -> Int) -> Int { j[a, a]() }
fn main() -> Int { with a = HP(0) { f[a](
    fn[c: P any, d: P any] || -> Int { with x = Fw[d] { k[c, x]() } }
) } }
