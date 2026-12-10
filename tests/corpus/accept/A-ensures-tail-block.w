// corpus.md §5.W.3 A-ensures-tail-block ✅ R-EnsureFact: the body's tail is a block whose own tail returns `r`, bounded by the `let` inside it; the check is made at that inner tail (clause 2), so `result < 8` holds and the caller indexes an 8-element array with the call
// A block is no value of the fragment: judged as one value it would have no bound, so only judging it at its tail, with the block's facts, establishes the atom.
//~ OUTCOME value 3
fn f(x: usize) -> usize ensures result < 8 {
    let q = x;
    { let r = bit_and(q, 7usize); r }
}
fn main() -> usize {
    let a = array_repeat(3usize, 8usize);
    array_get(&a, f(30usize))
}
