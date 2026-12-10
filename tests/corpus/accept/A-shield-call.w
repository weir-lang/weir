// corpus.md §5.K.4 A-shield-call ✅ R-Call Inside `shield`, a call that passes a `once` capability has no A edge

// --- shared setup ---
struct Tok: linear {}
fn finish(t: Tok) -> Unit { discard t }
// --- case ---

//~ OUTCOME value ()
fn wait[io: Io]() -> Unit { io.readable() }
fn main() -> Unit { with io = LocalExecutor { let t = Tok {}; shield { wait[io]() }; finish(t) } }
//| fn wait[io: Io]() -> Unit { io.readable() }
//| fn main() -> Unit { with io = LocalExecutor { let t = Tok {}; shield { wait[io]() }; finish(t) } }
