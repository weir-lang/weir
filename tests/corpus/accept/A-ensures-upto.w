// corpus.md §5.W.3 A-ensures-upto ✅ R-EnsureFact: `upto` declares `result <= 31`, its tail `if` establishes it on each branch, and the caller indexes a 32-element array with the call itself, which stands for a ghost the atom bounds (research/tree-spike.md gap 7)
// The B+tree spike's `m.kids[upto(&m.keys, k)]`: the count loop wraps, so only the tail's clamp proves the bound; the caller needs no `if` and no `& 31`.
//~ OUTCOME value 7
fn upto(keys: &Array[31] u64, k: u64) -> usize ensures result <= 31 {
    let c = 0usize;
    let i = 0usize;
    loop {
        if i >= 31usize { break () } else { () };
        if array_get(keys, i) < k { c = c +% 1usize } else { () };
        i = add_proved(i, 1usize);
    };
    if c <= 31usize { c } else { 31usize }
}
fn main() -> usize {
    let keys = array_repeat(5u64, 31usize);
    let kids = array_repeat(7usize, 32usize);
    array_get(&kids, upto(&keys, 9u64))
}
