// corpus.md §5.L.16 R-project-temporary-linear ❌ R-Linear

// Projecting `v` out of a linear temporary consumes it only in part (linear monitor).
//~ ERROR R-Linear @8
//~ UNCHECKED violation linear
struct L: linear { v: Int }
fn make() -> L { L { v: 1 } }
fn main() -> Int { make().v }
//| make().v   // L: linear
