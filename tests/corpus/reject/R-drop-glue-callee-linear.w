// corpus.md §5.L.3 R-drop-glue-callee-linear ❌ R-Linear

// `bad` is reached only from `D`'s drop glue; computing the glue's `get` atoms must not hide its diagnostics (linear monitor). `bad` is reached only from `D`'s drop glue: the ghost check that computes the glue's `get` atoms must not hide its diagnostics.
//~ ERROR R-Linear @7
//~ UNCHECKED violation linear
struct L: linear { n: Int }
fn bad() -> Unit { let l = L { n: 1 }; () }
struct D: destruct { n: Int } drop { bad() }
fn main() -> Unit { let d = D { n: 1 }; destroy d }
//| fn bad() -> Unit { let l = L { n: 1 }; () }
//| struct D: destruct { n: Int } drop { bad() }
