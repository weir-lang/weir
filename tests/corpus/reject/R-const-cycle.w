// corpus.md §5.W.16 R-const-cycle ❌ W-Const

// `f` declares a `Array[N] u8`, so checking `f` needs `N`'s value, and `N`'s initialiser calls `f`: a cycle (W-Const clause 2). Static only.
// --- shared setup ---
fn f() -> usize { let b: Array[N] u8 = array_repeat(0u8, N); bytes_len(array_view(&b)) }
// --- case ---
//~ ERROR W-Const @8
const N: usize = f();
fn main() -> usize { N }
//| fn f() -> usize { let b = [0u8; N]; b.len() }
//| const N: usize = f();
