// corpus.md §5.W.16 A-const-unit-bool ✅ W-Const: `Unit` and `Bool` `const`s read at run time

// `Unit` and `Bool` are frozen (W-Const clause 1); each use is the value the initialiser computed. `T` is true and `F` false, so value 2.
//~ OUTCOME value 2
const U: Unit = ();
const T: Bool = true;
const F: Bool = false;
fn main() -> Int { let u: Unit = U; if T { if F { 1 } else { 2 } } else { 3 } }
