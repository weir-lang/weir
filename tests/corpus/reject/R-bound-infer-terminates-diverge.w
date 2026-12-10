// corpus.md §5.P R-bound-infer-terminates-diverge ❌ R-Bound

// As A-bound-infer-terminates, with `a` a handler whose `store` clause loops: its row `{diverge}` is outside the inferred `terminates`. As A-bound-infer-terminates with an `Signal` handler that loops: its row holds `diverge`, outside `f`'s inferred `terminates`.
//~ ERROR R-Bound @7
handler SpinStore for Signal { tail store(m: Str) { loop {} } }
fn f[a: Signal, pr: Process]() -> Int { with p = RtFailsafe[a, pr] { p.panic("x") } }
fn main[pr: Process]() -> Int { with a = SpinStore { f[a, pr]() } }
