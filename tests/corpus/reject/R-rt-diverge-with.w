// corpus.md §5.K.14 R-rt-diverge-with ❌ R-Residual

// Unbounded recursion through a `with` is R-Residual under `realtime`; unchecked, the depth limit still fires though each `with` entry pushes several frames at once and steps over the exact limit. (kills `src/interp.rs:903:29: replace > with == in M<'a, 'p>::drive`) Unbounded recursion through a `with` performs `diverge`, which `realtime` excludes; unchecked, the call depth runs out even though each `with` entry pushes several frames at once.
//~ ERROR R-Residual @8
//~ UNCHECKED inconclusive depth
effect E { tail op e() -> Unit; }
handler H for E { tail e() { () } }
fn spin() -> Int within realtime { with h = H { spin() +% 1 } }
fn main() -> Int { { { spin() } } }
//| fn spin() -> Int within realtime { with h = H { spin() + 1 } }
//| fn main() -> Int { { { spin() } } }
