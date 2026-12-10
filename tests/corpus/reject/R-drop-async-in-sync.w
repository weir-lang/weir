// corpus.md §5.D R-drop-async-in-sync ❌ R-DropRow

// --- shared setup ---
effect Flush { linear op flush() -> Unit; }
handler Flusher for Flush { linear flush() cont k { resume k(()) } }
struct Conn: destruct {} drop[fl: Flush] { fl.flush() }
// --- case ---
// droprow(Conn) has a linear S; `f`'s Δ has no `Flush`.
//~ ERROR R-DropRow @11
//~ UNCHECKED violation ambient
fn f(c: Conn) -> Unit { destroy c }
fn main() -> Unit { with fl = Flusher { let c = Conn {}; f(c) } }
//| fn f(c: Conn) { }                                          // droprow(Conn) has a linear S; f's row has no suspend
