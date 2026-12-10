// corpus.md §5.S.6 R-noalias-bytes ❌ R-Loan: an `&mut Bytes[4]` handed beside a closure writing one of its bytes through a copy (decision 7973)
// A byte built-in walks its operand and accesses the bytes after: the walk's tag reaches the access through `na_span_via`/`na_span_use`. Unchecked, `g` writes byte 0 through `a`, `f()` writes it through `b`, `g` reads it through `a`: `noalias` on byte 0.
//~ ERROR R-Loan @6
//~ UNCHECKED violation noalias
fn g(a: &mut Bytes[4], f: fn() -> Unit) -> Int { byte_set(a, 0usize, 1u8); f(); from<u8, Int>(byte_at(a, 0usize)) }
fn main() -> Int { let k: Bytes[4] = bytes_new(4); let a = &mut k; let b = a; g(a, || -> Unit { byte_set(b, 0usize, 2u8) }) }
