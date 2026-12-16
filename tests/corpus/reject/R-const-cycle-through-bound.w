// corpus.md §5.K.203 R-const-cycle-through-bound ❌ W-Const: `N`'s initialiser calls `f`, whose `within` limit names `E`, whose op's type needs `N`
// (kills `src/check/consts.rs:374:5: replace bound_names with ()`; decision 6231) The effects and limits a bound expression names are edges of the `const` graph (W-Const clause 2), as R-const-cycle-through-type's written types are, so the cycle is found. The mutant dropped them and accepted the program. Static only.
//~ ERROR W-Const @8
// --- shared setup ---
effect E { tail op o(x: B) -> Unit; }
struct B: forget { b: Array[N] u8 }
fn f() -> usize within names only {E} ground {} { 1usize }
const N: usize = f();
fn main() -> usize { N }
