// corpus.md §5.K.14 R-conform-edge-site ❌ R-Conform, R-Conform

// R-Conform is reported at the first site of an excess edge, not at the clause: `p.park()`'s S in `nap` and in `pick`. (kills `src/check/handlers.rs:930:29: delete ! in Checker<'p>::check_clause`, `src/check/handlers.rs:931:29: delete ! in Checker<'p>::check_clause`)
//~ ERROR R-Conform @11
//~ ERROR R-Conform @15
effect Park { linear op park() -> Unit; }
handler Wake for Park { linear park() cont k { resume k(()) } }
effect Nap { tail op nap() -> Unit; tail op pick() -> Unit; }
handler H[p: Park] for Nap shared {
    tail nap() {
        p.park()
    }
    tail pick() {
        let b = 1;
        p.park()
    }
}
fn main() -> Unit { with w = Wake { with n = H[w] { n.nap(); n.pick() } } }
//| effect Park { linear op park() -> Unit; }
//| handler Wake for Park { linear park() cont k { resume k(()) } }
//| effect Nap { tail op nap() -> Unit; tail op pick() -> Unit; }
//| handler H[p: Park]: shared for Nap {
//|     tail nap() {
//|         p.park()
//|     }
//|     tail pick() {
//|         let b = 1;
//|         p.park()
//|     }
//| }
//| fn main() -> Unit { with w = Wake { with n = H[w] { n.nap(); n.pick() } } }
