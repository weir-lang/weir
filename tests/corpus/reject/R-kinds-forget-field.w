// corpus.md §5.K.2 R-kinds-forget-field ❌ R-Kinds

// --- shared setup ---
struct File: destruct { fd: Int } drop { event("close") }
// --- case ---
// Forgetting `P` would skip its field's destructor; a `forget` type has only `forget` fields.
//~ ERROR R-Kinds @8
struct P: forget { f: File }
fn main() -> Unit { let p = P { f: File { fd: 1 } }; forget p }
//| struct P: forget { f: File }
