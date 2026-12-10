// corpus.md §5.W.3 A-ensures-two-params ✅ R-EnsureFact: `pick`'s atoms name two parameters, `result >= lo` and `result < hi`; each is fixed in its own ghost at entry and the returns meet both, and the caller indexes an 8-element array with the call under `hi == 8`
// Each parameter term an atom names gets its own ghost term, at the callee's entry and at the call (R-EnsureFact clauses 2 and 3).
//~ OUTCOME value 3
fn pick(x: usize, lo: usize, hi: usize) -> usize requires lo < hi ensures result >= lo, result < hi {
    if x < lo { lo } else { if x < hi { x } else { sub_proved(hi, 1usize) } }
}
fn main() -> usize {
    let a = array_repeat(3usize, 8usize);
    let lo = 2usize;
    let hi = 8usize;
    let r = pick(30usize, lo, hi);
    array_get(&a, r)
}
