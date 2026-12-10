// corpus.md §5.K.3 R-canonical-arity ❌ R-Canonical

// a canonical consumer takes `self` and nothing else.
//~ ERROR R-Canonical @7
#[on_abort = close]
struct Conn: linear {}
fn close(c: Conn, code: Int) -> Unit { discard c }
fn main() -> Unit { () }
//| #[on_abort = close] struct Conn: linear {}
//| fn close(c: Conn, code: Int) -> Unit { discard c }
