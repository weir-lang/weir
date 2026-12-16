// corpus.md §5.K.33 R-const-cycle-silences-name ❌ W-Const: an item whose reach names a `const` without a value reports nothing else, a W-Name in its body included
// (kills `src/check/driver.rs:2187:46: replace && with || in Driver<'p>::finish`) `f` reads `N`, whose initialiser calls `f`: a cycle (W-Const clause 2), so `f`'s W-Name on `nope` is silenced (R-Comptime clause 2); only a name declared twice keeps its W-Name. Unchecked, `N` has no value.
//~ ERROR W-Const @6
//~ UNCHECKED ill-formed
fn f() -> usize { let b: Array[N] u8 = array_repeat(0u8, N); let z = nope; bytes_len(array_view(&b)) }
const N: usize = f();
fn main() -> usize { N }
