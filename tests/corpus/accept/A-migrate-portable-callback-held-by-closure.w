// corpus.md §5.K.33 A-migrate-portable-callback-held-by-closure ✅ R-Migrate: a `portable` callback parameter held across a call of another callback is not the caller's to check
// (kills `src/check/driver.rs:1536:31: replace match guard !cb.portable with true in Checker<'p>::check_fn_body`) `both` holds `k`, which captures the `portable` `g`, across its call of `f`; `mid` passes its own `g` and a closure that migrates. A portable callback's captures were checked where it was made, so `both`'s summary does not list `g` as held and the call needs no R-Migrate. Value 1.
//~ OUTCOME value 1
effect T { tail op t() -> Unit; }
handler H for T shared { tail t() { with io = WorkStealing { io.readable() } } }
fn both(g: fn() -> Unit portable, f: fn() -> Unit) -> Int { let k = || -> Unit { g() }; f(); k(); 1 }
fn mid(g: fn() -> Unit portable) -> Int { with h = H { both(g, || -> Unit { h.t() }) } }
fn main() -> Int { mid(|| -> Unit { () }) }
