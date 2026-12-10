// corpus.md §5.W.17 A-canon-abstract-install ✅ R-Canon: an installation at a type parameter bounded `canon(Eq)` is checked once against the trait bound and resolved per instance

// `same<T: canon(Eq)>` installs `canon Eq<T>` for an abstract `T`, checked as a `with` of `Eq`'s trait bound (R-Canon clause 4); the calls at `Int` and `Bool` resolve `EqInt` and `EqBool` (clause 5), each emitting its name. Value true.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { event("int"); *__self == *o } }
canon Eq<Int> = EqInt;
handler EqBool for Eq<Bool> { tail eq(__self: &Bool, o: &Bool) { event("bool"); if *__self { *o } else { if *o { false } else { true } } } }
canon Eq<Bool> = EqBool;
// --- case ---
//~ OUTCOME value true
//~ TRACE int, bool
fn same<T: canon(Eq)>(a: &T, b: &T) -> Bool { with h = canon Eq<T> { h.eq(a, b) } }
fn main() -> Bool {
    let i = 1;
    let b = true;
    if same<Int>(&i, &i) { same<Bool>(&b, &b) } else { false }
}
