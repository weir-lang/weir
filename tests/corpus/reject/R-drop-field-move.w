// corpus.md §5.K.1 R-drop-field-move ❌ W-Move Drop glue may move fields only out of `self`; a local's fields stay put

// --- shared setup ---
struct Inner: destruct { n: Int } drop { event("inner") }
struct Pair: destruct { a: Inner }
// --- case ---

//~ ERROR W-Move @10
//~ UNCHECKED violation object-liveness
struct Outer: destruct {} drop { let p = Pair { a: Inner { n: 1 } }; let x = p.a; destroy x; let n = p.a.n; destroy p }
fn main() -> Unit { let o = Outer {}; destroy o }
//| struct Outer: destruct {} drop { let p = Pair { a: Inner { n: 1 } }; let x = p.a; destroy x; let n = p.a.n; destroy p }
