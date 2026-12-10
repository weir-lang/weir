// corpus.md §5.S.4 R-loop-outer-ref-repointed-at-iteration-local ❌ R-Escape: an outer `&` re-pointed at a local of the loop body and read after the loop borrows storage that ends with the iteration (decision 7319's neighbour)
// Decision 7319 makes the dead generation of every loan taken before a loop before its fixpoint, so ending such a loan in the body is no escape; a borrow of the body's own storage still is, reported at the store into the outer holder.
//~ ERROR R-Escape @8
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let k = 0;
    let r = &k;
    for i in 0usize..2usize { let m = 1; r = &m };
    *r
}
