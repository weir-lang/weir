// corpus.md §5.S.4 R-loan-release-glue-uses-borrow-generic ❌ R-Loan: an `Rc` of a generic `Wrap<T>` at `T = HW`, whose `drop` body writes through the `&mut n`, destroyed while a shared borrow of `n` taken after it lives; and a value of a type parameter destroyed by a generic callee (R-Loan clause 1; decision 7203)
// The glue an instantiation runs counts as its type argument's; in `drop_t` the value's glue is unseen (R-Unseen), and the call hands `h` on, a use of it.
//~ ERROR R-Loan @13
//~ ERROR R-Loan @17
//~ UNCHECKED violation frozen-referent
struct HW: destruct { r: &mut Int } drop { *self.r = 7 }
struct Wrap<T>: destruct { t: T }
fn drop_t<T>(x: T) -> Unit { destroy x }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](Wrap<HW> { t: HW { r: &mut n } });
    let w = &n;
    destroy b;
    let k = 0;
    let h = HW { r: &mut k };
    let v = &k;
    drop_t<HW>(h);
    *w +% *v
}
