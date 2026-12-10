// corpus.md §5.W.17 R-canon-terminates-borrow-autoderef ❌ R-Canon: `x.[f]` reading through a borrow reaches behind another dereference, which clause 9 does not follow (decision 3852)
//~ ERROR R-Canon @17
// `DeriveEqR` serves `&T`, so `__self: &&T`, and `__self.[f]` reads a field of the `T` the inner borrow points to: what a borrow reaches is not the value's to own (R-Canon clause 9), unlike a `Box`'s contents (A-canon-terminates-box-autoderef), so its cycle through every `Eq` handler is neither structural nor descending (clauses 6 and 9, through clause 3). Static only: the run ends with value true. (kills `src/check/index.rs:3021:36: replace match guard matches!(&*bt, Ty::Named(..) | Ty::Param(_)) with true in Places<'a>::place`)
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler DeriveEqR<T: reflect struct(Eq)> for Eq<&T> {
    tail eq(__self: &&T, o: &&T) {
        comptime for f in fields<T>() {
            let same = with h = canon Eq<f> { h.eq(&__self.[f], &o.[f]) };
            if same { () } else { return false }
        };
        true
    }
}
struct Key: forget copy { a: Int, b: Int }
canon<T: reflect struct(Eq)> Eq<&T> = DeriveEqR<T>;
fn main() -> Bool {
    let k = Key { a: 1, b: 2 };
    let l = Key { a: 1, b: 2 };
    let rk = &k;
    let rl = &l;
    with h = canon Eq<&Key> { h.eq(&rk, &rl) }
}
