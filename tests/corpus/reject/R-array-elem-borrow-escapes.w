// corpus.md §5.W.25 R-array-elem-borrow-escapes ❌ R-Escape: an element borrow cannot outlive its array: the block's value borrows `a`, which ends with the block; run unchecked, the `borrow-liveness` monitor catches the read (decision 4350)
// The borrow of element 1 is the block's value; `a`'s storage ends at the block's `}`.
//~ ERROR R-Escape @6
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let r = { let a = [1, 2, 3]; array_ref(&a, 1usize) };
    *r
}
