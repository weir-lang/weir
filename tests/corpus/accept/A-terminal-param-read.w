// corpus.md §5.L.4 A-terminal-param-read ✅ R-Escape

// A `terminal` clause of a `raise` op runs before anything unwinds, so it may read its borrow parameter.
effect T2 { raise op boom(x: &Int) -> !; }
handler C[pr: Process] for T2 { terminal boom(x: &Int) { let y = *x; pr.abort() } }
fn f[t: T2]() -> Int { let z = 5; t.boom(&z) }
fn main[pr: Process]() -> Int { with t = C[pr] { f[t]() } }
