// corpus.md §5.K.42 R-raw-alloc-fuel-before-memory ❌ W-Type: an unrelated `let`; unchecked, a raw allocation of 2^24 slots pays its 32768 fuel units before its memory is counted, more than the run has (fuel limit)
// (kills `src/interp/raw.rs:122:35: replace * with + in M<'a, 'p, 't>::new_raw`) Decision 569: an unchecked corpus run has 10000 fuel units; the allocation's `16 · 2^24 / 8192` = 32768 exhaust them, where the mutant's `(16 + 2^24) / 8192` = 2048 leaves the run to count 2^28 bytes beside `one` and stop at the memory limit.
//~ ERROR W-Type @6
//~ UNCHECKED inconclusive fuel
fn main[al: Alloc]() -> Int {
    let bad: Bool = 1;
    let one: Array[1] u8 = array_repeat(0u8, 1);
    let q = alloc_raw<Int>[al](16777216usize);
    0
}
