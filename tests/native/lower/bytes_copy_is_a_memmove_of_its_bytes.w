// A by-value copy of a `Array[n] u8` is an `llvm.memmove` of its `n` bytes:
// Replaces tests/native.rs `bytes_copy_is_a_memmove_of_its_bytes`.
fn take(a: Array[4096] u8) -> u8 { byte_at(array_view(&a), 0usize) }
fn dup(b: &Array[4096] u8) -> u8 { let c = *b; take(c) +% take(*b) }
fn main() -> Int { let b: Array[4096] u8 = array_repeat(0u8, 4096); from<u8, Int>(dup(&b)) }

//> outcome: value 0
//> trace:
