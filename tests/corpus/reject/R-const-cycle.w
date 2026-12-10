// corpus.md §5.W.16 R-const-cycle ❌ W-Const

// `f` declares a `Bytes[N]`, so checking `f` needs `N`'s value, and `N`'s initialiser calls `f`: a cycle (W-Const clause 2). Static only.
// --- shared setup ---
fn f() -> usize { let b: Bytes[N] = bytes_new(N); bytes_len(&b) }
// --- case ---
//~ ERROR W-Const @8
const N: usize = f();
fn main() -> usize { N }
//| fn f() -> usize { let b = [0u8; N]; b.len() }
//| const N: usize = f();
