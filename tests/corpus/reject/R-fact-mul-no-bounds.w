// corpus.md §5.W.1 R-fact-mul-no-bounds ❌ R-EntryFact: `x < 4` and `y < 4` give `mul[p](x, y)` no bound, so `array_get(b, mul[p](x, y))` on eight elements is unproved
// Only sums and differences that cannot wrap, lengths and the operators of clauses 17–19 have bounds from their operands; a product is no value of the fragment and has none, so the index argument proves nothing (R-EntryFact clause 7). Unchecked, `3 · 3` reads past the end and fires `fact`.
//~ ERROR R-EntryFact @7
//~ UNCHECKED violation fact
fn pick[p: Panic](b: &Array[8] u64, x: usize, y: usize) -> u64 {
    if x < 4usize {
        if y < 4usize { array_get(b, mul[p](x, y)) } else { 0u64 }
    } else { 0u64 }
}
fn main[p: Panic]() -> u64 {
    let b = array_repeat(5u64, 8usize);
    pick[p](&b, 3usize, 3usize)
}
