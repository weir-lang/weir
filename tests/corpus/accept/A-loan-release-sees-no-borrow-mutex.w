// corpus.md §5.S.4 A-loan-release-sees-no-borrow-mutex ✅ value 0: a `Mutex` whose payload holds `&mut n` destroyed while a shared borrow of `n` taken after it lives: a `Mutex` has no glue of its own and `H` none at all (R-Loan clause 1; decision 7203)
// Precision row P2 of decision 7201 (holder `mutex`); Rust accepts it (`Mutex<H>` has no `Drop` of its own).
//~ OUTCOME value 0
struct H: destruct { r: &mut Int }
fn main() -> Int {
    let n = 0;
    let b = mutex(H { r: &mut n });
    let w = &n;
    destroy b;
    *w
}
