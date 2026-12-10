// corpus.md §5.W.1 R-fact-mask-join ❌ R-EntryFact: `i = c & 31` on one branch only: at the join `i` is at most `c`, which proves nothing of 32 slots
// Clause 6: a join keeps what both paths entail (decision 9590). Unchecked, the `else` path keeps `i = 40` and the read fires `fact`.
//~ ERROR R-EntryFact @8
//~ UNCHECKED violation fact
fn pick(b: &Array[32] u64, c: usize, m: usize) -> u64 {
    let i = c;
    if m > 3usize { i = bit_and(c, 31usize) } else { () };
    array_get(b, i)
}
fn main() -> u64 {
    let b = array_repeat(3u64, 32usize);
    pick(&b, 40usize, 0usize)
}
