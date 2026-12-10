// corpus.md §5.S.4 A-loan-release-sees-no-borrow-rc ✅ value 5: an `Rc` whose payload holds `&mut n` destroyed after a shared borrow of `n` taken past the `&mut`'s last use: its last handle's release frees the cell, no glue seeing the borrow (R-Loan clause 1; decision 7203)
// Precision row P2 of decision 7201 (holders `rc`, `rc-rc`); `H` is `destruct` with no `drop` body. R-loan-release-glue-uses-borrow-generic is the neighbour whose payload's glue sees the borrow. `n` is written through the `&mut` kept outside the handle, `mr`: a write through the payload's copy, `*(*b).r = 5`, is a write past a handle, W-Type since decision 7711.
//~ OUTCOME value 5
struct H: destruct { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let mr = &mut n;
    let b = rc[al](H { r: mr });
    *mr = 5;
    let w = &n;
    let t = *w;
    destroy b;
    t
}
