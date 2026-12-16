// corpus.md §5.K.33 R-const-cycle-through-type ❌ W-Const: `N`'s initialiser names `B` in a type, and `B` needs `N`
// (kills `src/check/consts.rs:237:5: replace ty_names with ()`) the item names in written types are edges of the `const` graph, so the cycle is found (W-Const clause 2).
//~ ERROR W-Const @6
struct B: forget { b: Array[N] u8 }
fn f() -> usize { let x: Option<B> = None; 1usize }
const N: usize = f();
fn main() -> usize { N }
