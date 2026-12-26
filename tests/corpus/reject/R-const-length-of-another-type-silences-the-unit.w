// corpus.md §5.K.207 R-const-length-of-another-type-silences-the-unit ❌ W-Const, R-UnusedCap: `f` and `g` name `K`, a `u32`, as a length, so neither is judged further: the `Bool` that is a number and the unused `t` go unsaid; `h`, which does not, is judged
// Found among generated programs, beside the self-hosted check.
//~ ERROR W-Const @8
//~ ERROR W-Const @9
//~ ERROR R-UnusedCap @10
//~ UNCHECKED outcome
const K: u32 = 1u32;
fn f[t: Throw](a: Array[K] u8) -> Int { let b: Bool = 1; 0 }
fn g() -> Int { let a: Array[K] u8 = array_repeat(0u8, 1); let b: Bool = 1; 0 }
fn h[t: Throw]() -> Int { 0 }
fn main() -> Int { 0 }
