// corpus.md §5.W.1 R-fact-if-picked-old-value ❌ R-OverflowFact, R-EntryFact: `w = if n > 100 { 5 } else { if w > 7 { sub_proved(w, 1) } else { sub_proved(w, 2) } }` gives the `else` path a bound on the old `w`, `w - 1`, which says nothing of the new one; read as a bound on the new `w` it is `w <= w - 1`, a dead path, and `w + 2 < 8` would follow from the `then` path alone; run unchecked with `w = 10` it indexes 11 and fires the `fact` monitor (decision 9991)
// `bind_picked` drops a bound naming the local it binds (the mutant keeping it accepted, decision 9998).
//~ ERROR R-OverflowFact @11
//~ ERROR R-EntryFact @11
//~ UNCHECKED violation fact
fn q(n: usize, m: usize) -> usize {
    let a = [10usize, 11usize, 12usize, 13usize, 14usize, 15usize, 16usize, 17usize];
    let w = m;
    if w > 6usize {
        w = if n > 100usize { 5usize } else { if w > 7usize { sub_proved(w, 1usize) } else { sub_proved(w, 2usize) } };
        array_get(&a, add_proved(w, 2usize))
    } else { 0usize }
}
fn main() -> usize { q(3usize, 10usize) }
