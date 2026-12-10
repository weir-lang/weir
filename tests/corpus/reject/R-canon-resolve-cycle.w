// corpus.md §5.K.34 R-canon-resolve-cycle ❌ R-Canon: `canon<T: canon(Eq)> Eq<T>` resolves `Eq<Int>` only through itself, so it does not resolve; unchecked, the per-use installation nests without end
// Resolution is inductive (R-Canon clause 5, decision 520): `Eq<Int>` matches the one declaration, whose bound needs `Eq<Int>` again. The checker used to recurse on it until its stack overflowed. Unchecked, `install_canon` installs `Again<Int>`'s trait capability `e` canonically, again and again, until the depth limit. (kills `src/interp.rs:2526:80: replace + with * in M<'a, 'p, 't>::install_canon`: without the depth count the nesting overflows the interpreter's stack)
//~ ERROR R-Canon @12
//~ UNCHECKED inconclusive depth
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler Again<T>[e: Eq<T>] for Eq<T> {
    tail eq(__self: &T, o: &T) { e.eq(__self, o) }
}
canon<T: canon(Eq)> Eq<T> = Again<T>;
fn main() -> Bool {
    let i = 1;
    with h = canon Eq<Int> { h.eq(&i, &i) }
}
