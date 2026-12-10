// corpus.md §5.P R-bound-terminates-through-handler ❌ R-Bound

// `fn g[c: Rd]() -> Int { with w = Wrap[c] { h[w]() } }` with `pub fn h[c: Rd terminates]`: `Wrap`'s row holds `c`'s, `*` under the default bound, so `g` infers `terminates` for `c`. `main` supplies a handler whose clause loops. `g` installs `Wrap` over `c` and supplies it to `h`, whose bound is `terminates`: `g` infers `terminates` for `c`, which `Spin` does not satisfy.
//~ ERROR R-Bound @10
effect Rd { tail op read() -> Int; }
handler Spin for Rd { tail read() { loop {} } }
handler Wrap[c: Rd] for Rd { tail read() { c.read() } }
pub fn h[c: Rd terminates]() -> Int { c.read() }
fn g[c: Rd]() -> Int { with w = Wrap[c] { h[w]() } }
fn main() -> Int { with s = Spin { g[s]() } }
