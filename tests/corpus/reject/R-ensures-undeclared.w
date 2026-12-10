// corpus.md §5.W.3 R-ensures-undeclared ❌ R-EntryFact: `three` declares no `ensures`, so its result has no facts whatever its body returns; the caller's index is R-EntryFact, and run unchecked it reads element 3 of three
// A function's result facts are only those it declares, private or `pub` (design decision 45; decision 12742 deleted the inference that gave a private one the facts of its returns).
//~ ERROR R-EntryFact @8
//~ UNCHECKED violation fact
fn three() -> usize { 3usize }
fn main() -> usize {
    let a = array_repeat(1usize, 3usize);
    array_get(&a, three())
}
