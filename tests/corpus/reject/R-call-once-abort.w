// corpus.md §5.K.4 R-call-once-abort ❌ R-Edge A call that passes a `once` capability takes an A edge, and linear `t` is unguarded (R-Call, R-Edge)

// --- shared setup ---
struct Tok: linear {}
fn finish(t: Tok) -> Unit { discard t }
// --- case ---

//~ ERROR R-Edge @11
//~ UNCHECKED violation linear
fn wait[io: Io]() -> Unit { io.readable() }
fn main() -> Unit { with io = LocalExecutor { let t = Tok {}; wait[io](); finish(t) } }
//| fn wait[io: Io]() -> Unit { io.readable() }
//| fn main() -> Unit { with io = LocalExecutor { let t = Tok {}; wait[io](); finish(t) } }
