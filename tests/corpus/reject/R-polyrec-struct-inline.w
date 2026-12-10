// corpus.md §5.V R-polyrec-struct-inline ❌ W-Type
//~ ERROR W-Type @4
// `S<T>` holds `S<Option<T>>` inline: infinite size and unbounded instances (W-Type clauses 5, 12). `D` holds `S<Int>`, whose inline instances grow without end: the size walk from `D` stops at the repeated head `S`, which is reported at its own declaration.
struct S<T: forget>: forget { x: T, y: Option<S<Option<T>>> }
struct D: forget { s: S<Int> }
fn main() -> Int { 0 }
