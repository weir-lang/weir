// corpus.md §5.K.4 R-terminal-calls-drop-loop ❌ R-Conform `drop_one` runs drop glue that loops

// --- shared setup ---
fn index[p: Panic](i: Int) -> Int { if i >= 3 { p.panic("oob") } else { i } }
// --- case ---
// `diverge` reaches through `destroy`.
//~ ERROR R-Conform @11
//~ UNCHECKED inconclusive fuel
struct Spinny: destruct {} drop { loop {} }
fn drop_one() -> Unit { let s = Spinny {}; destroy s }
handler Spin[f: Fatal] for Panic { terminal panic(m: Str) { drop_one(); f.fatal(m) } }
fn main[f: Fatal]() -> Int { with s = Spin[f] { index[s](7) } }
//| struct Spinny: destruct {} drop { loop {} }
//| fn drop_one() -> Unit { let s = Spinny {}; destroy s }
//| handler Spin[f: Fatal] for Panic { terminal panic(m: Str) { drop_one(); f.fatal(m) } }
//| fn main[f: Fatal]() -> Int { with s = Spin[f] { index[s](7) } }
