// corpus.md §5.V R-polyrec-mutual ❌ W-Type
//~ ERROR W-Type @4
// `f<T>` reaches itself at `f<Option<T>>` through `g` (W-Type clause 13).
fn f<T: copy>(n: Int, x: T) -> Int { if n == 0 { 0 } else { g<Option<T>>(n -% 1, Some<T>(x)) } }
fn g<U: copy>(n: Int, x: U) -> Int { f<U>(n, x) }
fn main() -> Int { f<Int>(3, 1) }
