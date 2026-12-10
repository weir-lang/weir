// corpus.md §5.K.17 A-bound-terminates-declared-row ✅ `pr` declares a row with `diverge`; inference meets it with `terminates`, leaving the other atoms, which `Quit` satisfies: its clause row is `{Stderr, Process}` with the root rows they run, `{io, block}` and `{halt}`, so the declared row names those ground atoms

// Outcome halt "abort". (decision 126 mutation pass; kills `row_meet`'s `diverge` filter)
//~ OUTCOME halt "abort"
//~ TRACE signal:fault, stderr:q
handler Quit[s: Stderr, p: Process] for Process { terminal abort() { s.write("q"); p.abort() } }
fn f[a: Signal, pr: Process row { block, io, halt, Stderr, Process, diverge }]() -> Int { with p = RtFailsafe[a, pr] { p.panic("x") } }
fn main[a: Signal, s: Stderr, pr: Process]() -> Int { with q = Quit[s, pr] { f[a, q]() } }
