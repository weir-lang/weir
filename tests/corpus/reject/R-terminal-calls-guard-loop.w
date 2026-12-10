// corpus.md §5.K.4 R-terminal-calls-guard-loop ❌ R-Conform `guarded` installs a canonical guard whose consumer loops

// --- shared setup ---
fn index[p: Panic](i: Int) -> Int { if i >= 3 { p.panic("oob") } else { i } }
// --- case ---
// `diverge` reaches every canonical consumer.
//~ ERROR R-Conform @13
#[on_abort = stuck]
struct Tok: linear {}
fn stuck(t: Tok) -> Unit { discard t; loop {} }
fn finish(t: Tok) -> Unit { discard t }
fn guarded() -> Unit { let t = Tok {}; let n = 1 on_abort t; finish(t) }
handler Spin[f: Fatal] for Panic { terminal panic(m: Str) { guarded(); f.fatal(m) } }
fn main[f: Fatal]() -> Int { with s = Spin[f] { index[s](7) } }
//| #[on_abort = stuck]
//| struct Tok: linear {}
//| fn stuck(t: Tok) -> Unit { discard t; loop {} }
//| fn finish(t: Tok) -> Unit { discard t }
//| fn guarded() -> Unit { let t = Tok {}; let n = 1 on_abort t; finish(t) }
//| handler Spin[f: Fatal] for Panic { terminal panic(m: Str) { guarded(); f.fatal(m) } }
//| fn main[f: Fatal]() -> Int { with s = Spin[f] { index[s](7) } }
