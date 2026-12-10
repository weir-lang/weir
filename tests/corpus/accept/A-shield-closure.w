// corpus.md §5.K.4 A-shield-closure ✅ R-Edge A closure checked inside `shield` sees the shield

// --- shared setup ---
struct Tok: linear {}
fn finish(t: Tok) -> Unit { discard t }
// --- case ---
// its `once` suspension has no A edge.
//~ OUTCOME value ()
fn main() -> Unit {
    with io = LocalExecutor { let t = Tok {}; shield { let w = || -> Unit { io.readable() }; w() }; finish(t) }
}
//| fn main() -> Unit {
//|     with io = LocalExecutor { let t = Tok {}; shield { let w = || -> Unit { io.readable() }; w() }; finish(t) }
//| }
