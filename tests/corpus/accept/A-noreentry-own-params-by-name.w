// corpus.md §5.J A-noreentry-own-params-by-name ✅ R-noreentry-own-params-handed's neighbours: called by name, the closure is checked against the two instances supplied; handed on, one that enters its parameters one after the other hands no op a closure (decision 16151)
//~ OUTCOME value 33
// --- shared setup ---
effect P { tail op p(f: fn() -> Int) -> Int; tail op q() -> Int; }
handler HP(mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail q() { self.n = self.n +% 10; self.n } }
fn f[c: P](g: fn[c: P any, d: P any]() -> Int) -> Int { g[c, c]() }
fn by_name() -> Int { with a = HP(0) { with b = HP(0) {
    let g = fn[c: P any, d: P any] || -> Int { c.p(|| -> Int { d.q() }) };
    g[a, b]()
} } }
fn handed() -> Int { with a = HP(0) { f[a](fn[c: P any, d: P any] || -> Int { let v = c.p(|| -> Int { 1 }); v +% d.q() +% 9 }) } }
fn main() -> Int { by_name() +% handed() }
