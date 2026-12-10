// corpus.md §5.W.17 R-canon-trait-cap-unbounded ❌ R-Canon

// `EqBox<T>` takes `e: Eq<T>`, which an installation supplies by installing `canon Eq<T>`; without `T: canon(Eq)` no canonical handler serves every `T` (R-Canon clauses 2 and 5). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler EqBox<T>[e: Eq<T>] for Eq<Box[_] T> {
    tail eq(__self: &Box[_] T, o: &Box[_] T) { e.eq(&**__self, &**o) }
}
// --- case ---
//~ ERROR R-Canon @13
canon<T> Eq<Box[_] T> = EqBox<T>;
fn main() -> Int { 0 }
