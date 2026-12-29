// corpus.md §5.K.207 A-entryfact-consts-that-wrap-at-their-width ✅ R-EntryFact: a sum, a difference and a product of fixed-width `const`s, each past its type's range, are known at the value it wraps to
// `A` is 4, `B` 255 and `C` 605032704.
//~ OUTCOME value 7
const A: u8 = 250 +% 10;
const B: u8 = A -% 5;
const C: u32 = 70000 *% 70000;
fn small(x: u8) -> u8 requires x < 10 { x }
fn big(x: u8) -> u8 requires x > 250 { x }
fn wide(x: u32) -> u32 requires x < 700000000 { x }
fn main() -> Int {
    if small(A) == 4u8 { if big(B) == 255u8 { if wide(C) == 605032704u32 { 7 } else { 1 } } else { 2 } } else { 3 }
}
