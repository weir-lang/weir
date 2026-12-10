// corpus.md §5.V R-polyrec-fn ❌ W-Type
//~ ERROR W-Type @4
// `f<T>` calls `f<Option<T>>`: monomorphisation needs `f<Int>`, `f<Option<Int>>`, … without end (W-Type clause 13).
fn f<T: copy>(n: Int, x: T) -> Int { if n == 0 { 0 } else { f<Option<T>>(n -% 1, Some<T>(x)) } }
fn main() -> Int { f<Int>(3, 1) }
