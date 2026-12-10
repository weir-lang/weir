// corpus.md §5.K.4 R-terminal-calls-loop ❌ R-Conform The callee loops, so the clause performs `diverge` (termination restriction)

// --- shared setup ---
fn index[p: Panic](i: Int) -> Int { if i >= 3 { p.panic("oob") } else { i } }
// --- case ---

//~ ERROR R-Conform @10
//~ UNCHECKED inconclusive fuel
fn spin() -> Unit { loop {} }
handler Spin[f: Fatal] for Panic { terminal panic(m: Str) { spin(); f.fatal(m) } }
fn main[f: Fatal]() -> Int { with s = Spin[f] { index[s](7) } }
//| fn spin() -> Unit { loop {} }
//| handler Spin[f: Fatal] for Panic { terminal panic(m: Str) { spin(); f.fatal(m) } }
//| fn main[f: Fatal]() -> Int { with s = Spin[f] { index[s](7) } }
