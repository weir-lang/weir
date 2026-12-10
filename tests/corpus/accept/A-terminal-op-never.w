// corpus.md §5.K.4 A-terminal-op-never ✅ R-Terminal A `terminal` op has type `!` whatever its declared result, so the clause cannot return (R-Terminal)

// --- shared setup ---
fn index[p: Panic](i: Int) -> Int { if i >= 3 { p.panic("oob") } else { i } }
// --- case ---

//~ OUTCOME halt "abort"
//~ TRACE oob
effect Stop { terminal op stop(m: Str) -> Unit; }
handler Stopper[p: Process] for Stop { terminal stop(m: Str) { event(m); p.abort() } }
handler Quit[s: Stop] for Panic { terminal panic(m: Str) { s.stop(m) } }
fn main[p: Process]() -> Int { with s = Stopper[p] { with q = Quit[s] { index[q](7) } } }
//| effect Stop { terminal op stop(m: Str) -> Unit; }
//| handler Stopper[p: Process] for Stop { terminal stop(m: Str) { event(m); p.abort() } }
//| handler Quit[s: Stop] for Panic { terminal panic(m: Str) { s.stop(m) } }
//| fn main[p: Process]() -> Int { with s = Stopper[p] { with q = Quit[s] { index[q](7) } } }
