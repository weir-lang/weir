// corpus.md §5.J R-noreentry-own-params-handed ❌ R-NoReentry: a closure handing an op of one of its capability parameters a closure that enters the other is handed on, and its holder supplies one instance for both (decision 16151)
// Only a call by name sees what is supplied (clause 9). Unchecked, `q` runs while `p` holds `&mut self.n`.
//~ ERROR R-NoReentry @10
//~ UNCHECKED violation receiver-loan
// --- shared setup ---
effect P { tail op p(f: fn() -> Int) -> Int; tail op q() -> Int; }
handler HP(mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail q() { self.n = self.n +% 10; self.n } }
fn f[c: P](g: fn[c: P any, d: P any]() -> Int) -> Int { g[c, c]() }
fn main() -> Int { with a = HP(0) { f[a](
    fn[c: P any, d: P any] || -> Int { c.p(|| -> Int { d.q() }) }
) } }
