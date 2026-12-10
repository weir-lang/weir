// corpus.md §5.K.4 R-terminal-calls-handler-loop ❌ R-Conform `run` installs a handler whose clause loops

// --- shared setup ---
fn index[p: Panic](i: Int) -> Int { if i >= 3 { p.panic("oob") } else { i } }
// --- case ---
// `diverge` reaches through handler clauses.
//~ ERROR R-Conform @12
//~ UNCHECKED inconclusive fuel
effect Tick { tail op tick() -> Unit; }
handler Looper for Tick { tail tick() { loop {} } }
fn run() -> Unit { with l = Looper { l.tick() } }
handler Spin[f: Fatal] for Panic { terminal panic(m: Str) { run(); f.fatal(m) } }
fn main[f: Fatal]() -> Int { with s = Spin[f] { index[s](7) } }
//| effect Tick { tail op tick() -> Unit; }
//| handler Looper for Tick { tail tick() { loop {} } }
//| fn run() -> Unit { with l = Looper { l.tick() } }
//| handler Spin[f: Fatal] for Panic { terminal panic(m: Str) { run(); f.fatal(m) } }
//| fn main[f: Fatal]() -> Int { with s = Spin[f] { index[s](7) } }
