// corpus.md §5.W.1 A-fact-if-picked-bounds ✅ R-EntryFact: `let w = if n > 100 { 5 } else { if n < 8 { n } else { 7 } }` binds `w` on the `else` path to no value but to the inner conditional's bounds, at most 7, which the join with `w = 5` keeps, so `array_get` into 8 elements is accepted (decision 9991)
// Clause 19: a branch tail that is no value of the fragment gives its bounds (the mutants skipping every bound, or every bound not naming `w`, refused it, decision 9998). Value 13.
//~ OUTCOME value 13
fn q(n: usize) -> usize {
    let a = [10usize, 11usize, 12usize, 13usize, 14usize, 15usize, 16usize, 17usize];
    let w = if n > 100usize { 5usize } else { if n < 8usize { n } else { 7usize } };
    array_get(&a, w)
}
fn main() -> usize { q(3usize) }
