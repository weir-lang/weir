// corpus.md §5.J A-noreentry-installed-fn-apart ✅ R-NoReentry: R-noreentry-installed-fn's neighbours: two instances, a `c` that reaches `d` and not the other way, and a handler that is given no `P`, its op a `raise` (decision 16510)
// `FP[a]` for `c` and `a` for `d`: `a` does not reach `FP[a]`, whose clause runs the closure under its own receiver alone.
//~ OUTCOME value 131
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
handler FP[o: P] for P { tail p(f: fn() -> Int) { f() } tail q() { o.q() } }
effect R { raise op r() -> !; }
handler HR for R { raise r() { 7 } }
fn kr[c: P, x: R]() -> Int { c.p(|| -> Int { x.r() }) }
fn raises[c: P]() -> Int { with x = HR { kr[c, x]() } }
fn main() -> Int { with a = HP(0) { with b = HP(0) { with c = FP[a] {
    one[a, b]() +% deeper[a, b]() +% canonical[a, b]() +% outer[a, b]() +% one[c, a]() +% raises[a]()
} } } }
