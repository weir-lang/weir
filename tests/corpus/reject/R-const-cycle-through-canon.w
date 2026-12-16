// corpus.md §5.K R-const-cycle-through-canon ❌ W-Const: `N`'s initialiser calls `f`, whose limit names `Eq`, whose `canon` for `B` needs `N`
// (kills `src/check/index.rs: replace Index<'p>::canon_table -> CanonTable<'p> with Default::default()`; decision 10355) A trait effect's `canon` declarations are edges of the `const` graph from the effect (W-Const clause 2), so a cycle closed through one is found, as R-const-cycle-through-bound's is through a bound. The mutant handed the checker's graph no canon table and accepted the program. Static only.
//~ ERROR W-Const @10
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
struct B: forget { b: Array[N] u8 }
handler EqB for Eq<B> { tail eq(__self: &B, o: &B) { true } }
canon Eq<B> = EqB;
fn f() -> usize within names only {Eq} ground {} { 1usize }
const N: usize = f();
fn main() -> usize { N }
