// corpus.md §5.P A-bound-infer-terminates ✅ `fn f[a: Signal, pr: Process]() -> Int { with p = RtFailsafe[a, pr] { p.panic("x") } }`

// the `terminal` clause performs on both parameters, and the termination restriction needs neither row to hold `diverge`. The `diverge` fact's causes are both parameters' `terminates`, so both narrow, which the root's capabilities satisfy. Halt "abort", trace `signal:fault`.
//~ OUTCOME halt "abort"
//~ TRACE signal:fault
fn f[a: Signal, pr: Process]() -> Int { with p = RtFailsafe[a, pr] { p.panic("x") } }
fn main[a: Signal, pr: Process]() -> Int { f[a, pr]() }
