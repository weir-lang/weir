// corpus.md §5.W.17 R-canon-trait-cap-row-outside ❌ R-Canon

// `EqShown<T>` takes `s: Show<T>`, whose row `{ Stderr }` is outside `Eq`'s empty row: installing `canon Show<T>` inside `canon Eq<…>` would need a capability the installation is not given (R-Canon clause 2). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
effect Show<Self_> { tail op show(x: &Self_) -> Unit row { Stderr }; }
handler EqShown<T>[s: Show<T>] for Eq<Box[_] T> {
    tail eq(__self: &Box[_] T, o: &Box[_] T) { s.show(&**__self); true }
}
// --- case ---
//~ ERROR R-Canon @12
canon<T: canon(Show)> Eq<Box[_] T> = EqShown<T>;
fn main() -> Int { 0 }
