// corpus.md §5.W.17 A-canon-resolve-other-trait-same-type ✅ R-Canon: `canon<T: canon(Eq)> Ord<T>` resolves `Ord<Int>` through `Eq<Int>`, a requirement at the same type but of another trait, which is no repeat of the one being resolved
// Decision 10830 (R-Canon clauses 5, 13): only a requirement of the same trait at the same arguments is needed again while it is being resolved (decision 520, R-canon-resolve-cycle); the chain of open requirements is searched for it by hash, then trait and arguments. Value true.
//~ OUTCOME value true
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
effect Ord<Self_> { tail op le(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler OrdVia<T>[e: Eq<T>] for Ord<T> { tail le(__self: &T, o: &T) { e.eq(__self, o) } }
canon<T: canon(Eq)> Ord<T> = OrdVia<T>;
fn main() -> Bool {
    let i = 1;
    with h = canon Ord<Int> { h.le(&i, &i) }
}
