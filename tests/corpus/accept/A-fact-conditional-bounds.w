// corpus.md §5.W.1 A-fact-conditional-bounds ✅ R-OverflowFact: `if a < b { a } else { b }` over values of the fragment is at most `a` and at most `b`, each branch's value bounded on the facts its condition leaves, so `level = min(height, DEPTH)` proves `path[level]` as `level` counts down, and `if i <= 31 { i } else { 31 }` proves `b[j]`
// Clause 19 (decision 9592): the conditional's bounds are those of its two sides and its two values that bound the value on both branches: `level <= DEPTH` (line 6), kept by the loop as `level` only decreases; `j <= 31` (line 17). Values 32 and 9: 41.
//~ OUTCOME value 41
const DEPTH: usize = 16usize;
fn walk(path: &Array[16] usize, height: usize) -> usize {
    let level = if height < DEPTH { height } else { DEPTH };
    let s: usize = 0usize;
    loop {
        if level > 0usize {
            level = sub_proved(level, 1usize);
            s = s +% array_get(path, level)
        } else { break }
    };
    s
}
fn floor(b: &Array[32] u64, i: usize) -> u64 {
    let j = if i <= 31usize { i } else { 31usize };
    array_get(b, j)
}
fn main() -> u64 {
    let p = array_repeat(2usize, 16usize);
    let b = array_repeat(9u64, 32usize);
    from<usize, u64>(walk(&p, 40usize)) +% floor(&b, 1000usize)
}
