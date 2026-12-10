// corpus.md §5.S.4 A-loan-release-sees-no-borrow-box ✅ value 5: a `Box` holding `&mut n` destroyed after a shared borrow of `n` taken past the `&mut`'s last use: the release runs no glue that sees the borrow, so it uses none (R-Loan clause 1; decision 7203)
// Precision row P2 of decision 7201, rejected at the round's merged tip: `&n` ends the `&mut n` the box holds (clause 14), and `destroy[fr] b` counted as a use of everything `b` holds. Freeing the box reads no borrow; Rust accepts the same (`Box`'s drop is `#[may_dangle]`, `H` has no `Drop`). R-loan-release-glue-uses-borrow-write is the neighbour whose glue writes through the borrow.
//~ OUTCOME value 5
struct H: forget { r: &mut Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let n = 0;
    let b = new[al] H { r: &mut n };
    *(*b).r = 5;
    let w = &n;
    let t = *w;
    destroy[fr] b;
    t
}
