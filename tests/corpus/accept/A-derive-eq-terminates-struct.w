// corpus.md §5.W.17 A-derive-eq-terminates-struct ✅ R-Canon: a derived `Eq` is canonical for a `terminates` trait at a struct of `Int`s and runs under `realtime` (decision 3815; formerly R-Canon)
// The probe `spikes/stdlib/gaps/derive_terminates.weir` in Core W. `DeriveEq` installs `canon Eq<f>` for each field, which as far as the check knows may be `DeriveEq` again, but it performs `eq` there only on `&__self.[f]`, a field of `*__self`: each edge of that cycle hands the op a strict part of the value its own `&Self` argument borrows, which the shared borrow freezes, so the cycle descends a finite tree and ends (R-Canon clause 9). No `diverge` arises from it (R-NoAmbient clause 1), so `same` takes the capability under `realtime`. A-derive-eq-terminates-tree descends through variant views. Value true.
//~ OUTCOME value true
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler DeriveEq<T: reflect struct(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) {
        comptime for f in fields<T>() {
            let same = with h = canon Eq<f> { h.eq(&__self.[f], &o.[f]) };
            if same { () } else { return false }
        };
        true
    }
}
struct Key: forget copy { a: Int, b: Int }
canon Eq<Key> = DeriveEq<Key>;
fn same<T>[Eq: Eq<T>](x: &T, y: &T) -> Bool within realtime { Eq.eq(x, y) }
fn main() -> Bool {
    let k = Key { a: 1, b: 2 };
    let l = Key { a: 1, b: 2 };
    with h = canon Eq<Key> { same<Key>[h](&k, &l) }
}
//| trait Eq { fn eq(&self, o: &Self) -> Bool terminates; }
//| impl DeriveEq<T: reflect struct(Eq)> Eq for T {
//|     fn eq(&self, o: &T) -> Bool {
//|         comptime for f in fields::<T>() { if !self.[f].eq(&o.[f]) { return false } }
//|         true
//|     }
//| }
//| struct Key: copy { a: Int, b: Int }
//| impl Eq for Key = DeriveEq;
//| fn same<T: Eq>(x: &T, y: &T) -> Bool within realtime { x.eq(y) }
