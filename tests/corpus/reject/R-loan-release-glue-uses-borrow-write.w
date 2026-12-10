// corpus.md §5.S.4 R-loan-release-glue-uses-borrow-write ❌ R-Loan: a `Box` of a struct whose `drop` body writes through the `&mut n` it holds, destroyed while a shared borrow of `n` taken after it lives: the release runs glue that sees the borrow, so it uses the ended loan (R-Loan clause 1; decision 7203)
// A-loan-release-sees-no-borrow-box's neighbour. Unchecked, the glue writes `n` under `w` (frozen-referent); Rust refuses it too (E0502: `&n` while the `&mut` lives until `H`'s `Drop`).
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct H: destruct { r: &mut Int } drop { *self.r = 7 }
fn main[al: Alloc, fr: Free]() -> Int {
    let n = 0;
    let b = new[al] H { r: &mut n };
    let w = &n;
    destroy[fr] b;
    *w
}
