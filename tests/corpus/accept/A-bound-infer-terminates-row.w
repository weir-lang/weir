// corpus.md §5.P A-bound-infer-terminates-row ✅ As A-bound-infer-terminates, with `pr` a user `Process` handler that writes to `Stderr` before the root's `abort`

// The `diverge` fact's cause is `terminates`, not a row, so `pr`'s row is not narrowed further, which this handler's `{Stderr, Process}` would not satisfy. Halt "abort", trace `signal:fault, stderr:q`.
//~ OUTCOME halt "abort"
//~ TRACE signal:fault, stderr:q
handler Quit[s: Stderr, p: Process] for Process { terminal abort() { s.write("q"); p.abort() } }
fn f[a: Signal, pr: Process]() -> Int { with p = RtFailsafe[a, pr] { p.panic("x") } }
fn main[a: Signal, s: Stderr, pr: Process]() -> Int { with q = Quit[s, pr] { f[a, q]() } }
