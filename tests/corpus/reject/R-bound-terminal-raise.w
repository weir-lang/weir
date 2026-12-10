// corpus.md §5.P.2 R-bound-terminal-raise ❌ R-Bound

// `handler Fail[t: Throw] for Die { terminal die() { t.throw("x") } }` checked once infers `throw: terminal` and `terminates` for `t` (the termination restriction); `with d = Fail[t]` under the root `Throw` (`raise`) does not satisfy them. Unchecked, the throw returns out of the `terminal` clause (terminal-return monitor).
//~ ERROR R-Bound @8
//~ UNCHECKED violation terminal-return
effect Die { terminal op die() -> !; }
handler Fail[t: Throw] for Die { terminal die() { t.throw("x") } }
fn main[t: Throw]() -> Unit { with d = Fail[t] { d.die() } }
