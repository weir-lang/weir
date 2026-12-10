// corpus.md §5.K.4 R-terminal-calls-loop-transitive ❌ R-Conform `outer` reaches a looping callee

// --- shared setup ---
fn index[p: Panic](i: Int) -> Int { if i >= 3 { p.panic("oob") } else { i } }
// --- case ---
// `diverge` is transitive over the call graph.
//~ ERROR R-Conform @11
//~ UNCHECKED inconclusive fuel
fn spin() -> Unit { loop {} }
fn outer() -> Unit { spin() }
handler Spin[f: Fatal] for Panic { terminal panic(m: Str) { outer(); f.fatal(m) } }
fn main[f: Fatal]() -> Int { with s = Spin[f] { index[s](7) } }
//| fn spin() -> Unit { loop {} }
//| fn outer() -> Unit { spin() }
//| handler Spin[f: Fatal] for Panic { terminal panic(m: Str) { outer(); f.fatal(m) } }
//| fn main[f: Fatal]() -> Int { with s = Spin[f] { index[s](7) } }
