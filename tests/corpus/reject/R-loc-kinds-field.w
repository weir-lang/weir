// corpus.md §5.L.13 R-loc-kinds-field ❌ R-Kinds

// A field its struct's kind cannot hold is reported at the field. A field whose kind its struct cannot hold is reported at the field, on its own line.
//~ ERROR R-Kinds @8
struct File: destruct { fd: Int } drop { event("close") }
struct P: forget {
    n: Int,
    f: File
}
fn main() -> Unit { let p = P { n: 0, f: File { fd: 1 } }; forget p }
