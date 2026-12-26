// corpus.md §5.K.208 A-fact-bounds-computed-from-literals ✅ a bound that an operation computes from literals is the number it comes to, whichever form of the operation it is
// Found by breaking the self-hosted check: with a mutant of `operation` (value.weir) it told otherwise, and no other case showed it.
//~ OUTCOME value 0
fn f(i: usize) -> Int {
    let a: Array[8] Int = array_repeat(0, 8);
    let r = if i < add_proved(4usize, 4usize) { array_get(&a, i) } else { 0 };
    let r = if i < sub_proved(12usize, 4usize) { array_get(&a, i) } else { r };
    let r = if i < div_proved(16usize, 2usize) { array_get(&a, i) } else { r };
    let r = if i < rem_proved(18usize, 10usize) { array_get(&a, i) } else { r };
    let r = if i < shl_proved(1usize, 3u32) { array_get(&a, i) } else { r };
    let r = if i < shr_proved(64usize, 3u32) { array_get(&a, i) } else { r };
    let r = if i < bit_and(15usize, 8usize) { array_get(&a, i) } else { r };
    let r = if i < bit_xor(12usize, 4usize) { array_get(&a, i) } else { r };
    let r = if i < bit_or(8usize, 8usize) { array_get(&a, i) } else { r };
    let r = if i < 12usize -% 4usize { array_get(&a, i) } else { r };
    let r = if i < 4usize +% 4usize { array_get(&a, i) } else { r };
    let r = if i < 4usize *% 2usize { array_get(&a, i) } else { r };
    r
}
fn main() -> Int { f(1usize) }
