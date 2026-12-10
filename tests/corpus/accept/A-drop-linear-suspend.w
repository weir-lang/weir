// corpus.md §5.K.3 A-drop-linear-suspend ✅ R-DropRow

// S ∈ ω_drop is allowed when it comes from a `linear` op.
//~ OUTCOME value ()
//~ TRACE flushed
effect Flush { linear op flush() -> Unit; }
handler Flusher for Flush { linear flush() cont k { event("flushed"); resume k(()) } }
struct Conn: destruct {} drop[fl: Flush] { fl.flush() }
fn main() -> Unit { with fl = Flusher { let c = Conn {}; destroy c } }
//| struct Conn: destruct {} drop[fl: Flush] { fl.flush() }
//| with fl = Flusher { let c = Conn {}; destroy c }   // trace: flushed
