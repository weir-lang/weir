// corpus.md §5.S.4 R-loan-release-glue-uses-borrow-nested ❌ R-Loan: a `Mutex` of a struct holding, by value, a struct whose `drop` body writes through the `&mut n`, destroyed while a shared borrow of `n` taken after it lives (R-Loan clause 1; decision 7203)
// The glue seeing the borrow is a field's, at any depth. A-loan-release-sees-no-borrow-forget is the neighbour whose only glue holds no borrow.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct HW: destruct { r: &mut Int } drop { *self.r = 7 }
struct HN: destruct { h: HW }
fn main() -> Int {
    let n = 0;
    let b = mutex(HN { h: HW { r: &mut n } });
    let w = &n;
    destroy b;
    *w
}
