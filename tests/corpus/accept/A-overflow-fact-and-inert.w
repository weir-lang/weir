// corpus.md §5.W.1 A-overflow-fact-and-inert ✅ R-OverflowFact: `c && d` and `c || d` keep `c`'s facts past a `d` that writes nothing: a call that changes no term, a negated comparison, a comparison
// `small(hi)` is handed no capability and writes through no argument, and `hi != 9u32` is an `if` on literals, so `lo < hi` holds where `sub_proved(hi, lo)` reads it; `i == 7u32` writes nothing, so `i < n` holds in the `else` (decision 689). Value 3 + 4 + 3.
//~ OUTCOME value 10
fn small(x: u32) -> Bool { x <= 9u32 }
fn f(lo: u32, hi: u32) -> u32 {
    if if lo < hi { small(hi) } else { false } { sub_proved(hi, lo) } else { 0u32 }
}
fn g(lo: u32, hi: u32) -> u32 {
    if if lo < hi { if hi == 9u32 { false } else { true } } else { false } { sub_proved(hi, lo) } else { 0u32 }
}
fn h(i: u32, n: u32) -> u32 {
    if if n <= i { true } else { i == 7u32 } { 0u32 } else { sub_proved(n, i) }
}
fn main() -> u32 { (f(2u32, 5u32) +% g(1u32, 5u32)) +% h(2u32, 5u32) }
