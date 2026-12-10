// corpus.md §5.L.2 R-terminal-clause-returns ❌ R-Conform

// The `terminal` clause records an event and returns instead of reaching an outer terminal op (terminal-return monitor).
//~ ERROR R-Conform @6
//~ UNCHECKED violation terminal-return
handler Quiet for Panic { terminal panic(m: Str) { event("q") } }
fn index[p: Panic](i: Int) -> Int { if i > 3 { p.panic("oob") } else { i } }
fn main() -> Int { with q = Quiet { index[q](7) } }
//| handler Quiet for Panic { terminal panic(m: Str) { event("q") } }
//| with q = Quiet { index[q](7) }
