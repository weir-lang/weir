// corpus.md §5.W.17 R-canon-overlap ❌ R-Canon

// `Box[_] Int` is an instance of `Box[_] T`, so `Eq<Box[_] Int>` would have two canonical handlers (R-Canon clause 1, decision 498). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler EqBox<T>[e: Eq<T>] for Eq<Box[_] T> {
    tail eq(__self: &Box[_] T, o: &Box[_] T) { e.eq(&**__self, &**o) }
}
handler EqBoxInt for Eq<Box[_] Int> { tail eq(__self: &Box[_] Int, o: &Box[_] Int) { **__self == **o } }
canon<T: canon(Eq)> Eq<Box[_] T> = EqBox<T>;
// --- case ---
//~ ERROR R-Canon @15
canon Eq<Box[_] Int> = EqBoxInt;
fn main() -> Int { 0 }
