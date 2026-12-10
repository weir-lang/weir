// corpus.md §5.K.4 R-terminal-guard-loop ❌ R-Conform The clause's own canonical guard may run a looping consumer

// --- shared setup ---
fn index[p: Panic](i: Int) -> Int { if i >= 3 { p.panic("oob") } else { i } }
// --- case ---
// the guard's `diverge` counts.
//~ ERROR R-Conform @12
#[on_abort = stuck]
struct Tok: linear {}
fn stuck(t: Tok) -> Unit { discard t; loop {} }
fn finish(t: Tok) -> Unit { discard t }
handler Spin[f: Fatal] for Panic { terminal panic(m: Str) { let t = Tok {}; let n = 1 on_abort t; finish(t); f.fatal(m) } }
fn main[f: Fatal]() -> Int { with s = Spin[f] { index[s](7) } }
//| #[on_abort = stuck]
//| struct Tok: linear {}
//| fn stuck(t: Tok) -> Unit { discard t; loop {} }
//| fn finish(t: Tok) -> Unit { discard t }
//| handler Spin[f: Fatal] for Panic { terminal panic(m: Str) { let t = Tok {}; let n = 1 on_abort t; finish(t); f.fatal(m) } }
//| fn main[f: Fatal]() -> Int { with s = Spin[f] { index[s](7) } }
