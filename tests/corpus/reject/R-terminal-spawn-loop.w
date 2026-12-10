// corpus.md §5.K.4 R-terminal-spawn-loop ❌ R-Conform A loop the clause runs; its `diverge` is the clause's (the `Nursery` child that ran it was a vehicle)

// --- shared setup ---
fn index[p: Panic](i: Int) -> Int { if i >= 3 { p.panic("oob") } else { i } }
// --- case ---

//~ ERROR R-Conform @10
//~ UNCHECKED inconclusive fuel
handler Spin[f: Fatal] for Panic {
    terminal panic(m: Str) { loop {}; f.fatal(m) }
}
fn main[f: Fatal]() -> Int { with s = Spin[f] { index[s](7) } }
//| fn index(i: Int) -> Int with Panic { if i >= 3 { panic("oob") } else { i } }
//| fn run(f: fn()) { f() }
//| handler Spin for Panic with Fatal {
//|     terminal fn panic(m: Str) { run(|| { loop {} }); fatal(m) }
//| }
//| fn main() -> Int with Fatal { with Spin { index(7) } }
