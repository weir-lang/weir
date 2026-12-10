// corpus.md §5.K.4 R-guard-moved ❌ W-GuardMoved The guarded expression moves the value its guard consumes

// --- shared setup ---
struct Tok: linear {}
fn finish(t: Tok) -> Unit { discard t }
// --- case ---

//~ ERROR W-GuardMoved @11
//~ UNCHECKED violation object-liveness
fn take_then_throw[t: Throw](tok: Tok) -> Int { discard tok; t.throw("x") }
fn main[t: Throw]() -> Unit { let tok = Tok {}; let n = take_then_throw[t](tok) on_abort { finish(tok) }; () }
//| fn take_then_throw[t: Throw](tok: Tok) -> Int { discard tok; t.throw("x") }
//| fn main[t: Throw]() -> Unit { let tok = Tok {}; let n = take_then_throw[t](tok) on_abort { finish(tok) }; () }
