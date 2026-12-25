// corpus.md §5.J R-noreentry-installed-fn ❌ R-NoReentry: a function calls one that hands `c.p` a closure entering a handler it installs over its parameter `d` (directly, over another handler, as a canonical installation, in its own callee), and `main` supplies one instance for both (decision 16510)
// `k` records `g ↦ c`; at each call here `g` is an installed handler, and the pair its caller judges is of the `d` it reaches (clauses 6 and 7).
//~ ERROR R-NoReentry @25
//~ ERROR R-NoReentry @26
//~ ERROR R-NoReentry @27
//~ ERROR R-NoReentry @28
//~ UNCHECKED violation receiver-loan
// --- shared setup ---
effect P { tail op p(f: fn() -> Int) -> Int; tail op q() -> Int; }
handler HP(mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail q() { self.n = self.n +% 10; self.n } }
effect G { tail op g() -> Int; }
handler Fw[o: P] for G { tail g() { o.q() } }
fn k[c: P, g: G]() -> Int { c.p(|| -> Int { g.g() }) }
handler Fg[o: G] for G { tail g() { o.g() } }
effect S<Self_> { tail op s(x: &Self_) -> Int row { P }; }
struct K: forget copy { k: Int }
handler SK[o: P] for S<K> { tail s(x: &K) { o.q() } }
canon S<K> = SK;
fn ks[c: P, g: S<K>]() -> Int { c.p(|| -> Int { let v = K { k: 1 }; g.s(&v) }) }
fn one[c: P, d: P]() -> Int { with x = Fw[d] { k[c, x]() } }
fn deeper[c: P, d: P]() -> Int { with y = Fw[d] { with x = Fg[y] { k[c, x]() } } }
fn canonical[c: P, d: P]() -> Int { with x = canon S<K>[d] { ks[c, x]() } }
fn outer[c: P, d: P]() -> Int { one[c, d]() }
fn main() -> Int { with a = HP(0) {
    let v1 = one[a, a]();
    let v2 = deeper[a, a]();
    let v3 = canonical[a, a]();
    v1 +% v2 +% v3 +% outer[a, a]()
} }
