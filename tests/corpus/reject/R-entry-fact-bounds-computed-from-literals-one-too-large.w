// corpus.md §5.K.208 R-entry-fact-bounds-computed-from-literals-one-too-large ❌ R-EntryFact: each bound comes to 9 or more, and the array has 8 elements; 1 shifted by 4 and 128 by 3 are 16
// Found by breaking the self-hosted check: with a mutant of `operation` (value.weir) it told otherwise, and no other case showed it.
//~ ERROR R-EntryFact @15
//~ ERROR R-EntryFact @16
//~ ERROR R-EntryFact @17
//~ ERROR R-EntryFact @18
//~ ERROR R-EntryFact @19
//~ ERROR R-EntryFact @20
//~ ERROR R-EntryFact @21
//~ ERROR R-EntryFact @22
//~ ERROR R-EntryFact @23
//~ UNCHECKED outcome
fn f(i: usize) -> Int {
    let a: Array[8] Int = array_repeat(0, 8);
    let r = if i < shl_proved(1usize, 4u32) { array_get(&a, i) } else { 0 };
    let r = if i < shr_proved(128usize, 3u32) { array_get(&a, i) } else { r };
    let r = if i < bit_and(15usize, 9usize) { array_get(&a, i) } else { r };
    let r = if i < bit_xor(12usize, 5usize) { array_get(&a, i) } else { r };
    let r = if i < bit_or(8usize, 1usize) { array_get(&a, i) } else { r };
    let r = if i < add_proved(4usize, 5usize) { array_get(&a, i) } else { r };
    let r = if i < sub_proved(12usize, 3usize) { array_get(&a, i) } else { r };
    let r = if i < div_proved(18usize, 2usize) { array_get(&a, i) } else { r };
    let r = if i < rem_proved(19usize, 10usize) { array_get(&a, i) } else { r };
    r
}
fn main() -> Int { f(1usize) }
