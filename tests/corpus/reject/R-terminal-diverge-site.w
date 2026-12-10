// corpus.md §5.K.14 R-terminal-diverge-site ❌ R-Conform

// A `terminal` clause that loops is reported at the `loop`, not at the clause. (kills `src/check/eff.rs:282:9: replace Eff::diverge_site -> Option<Span> with None`)
//~ ERROR R-Conform @10
//~ UNCHECKED inconclusive fuel
fn index[p: Panic](i: Int) -> Int { if i >= 3 { p.panic("oob") } else { i } }
handler Spin[f: Fatal] for Panic {
    terminal panic(m: Str) {
        event(m);
        loop {};
        f.fatal(m)
    }
}
fn main[f: Fatal]() -> Int { with s = Spin[f] { index[s](7) } }
//| fn index[p: Panic](i: Int) -> Int { if i >= 3 { p.panic("oob") } else { i } }
//| handler Spin[f: Fatal] for Panic {
//|     terminal panic(m: Str) {
//|         event(m);
//|         loop {};
//|         f.fatal(m)
//|     }
//| }
//| fn main[f: Fatal]() -> Int { with s = Spin[f] { index[s](7) } }
