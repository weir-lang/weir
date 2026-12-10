// corpus.md §5.K.196 R-mut-gate-canon-later-arg-mismatch ❌ R-Canon: `canon Iter<Count, Bool>` where only `canon Iter<Count, Int>` is declared: a declaration whose `Self` matches serves only if its later arguments match too (R-Canon clause 5, decision 4065)
// (kills `src/check/reflect.rs:164:13: replace && with || in Index<'p>::canon_match`, as of c44e5395, under which a declaration of as many arguments matching `Self` served whatever the rest)
//~ ERROR R-Canon @13
//~ UNCHECKED ill-formed
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Count: destruct { n: Int, max: Int }
handler Iter__Count for Iter<Count, Int> {
    tail next(__self: &mut Count) { None<Int>() }
}
canon Iter<Count, Int> = Iter__Count;
fn main() -> Int {
    let c = Count { n: 0, max: 4 };
    match with h = canon Iter<Count, Bool> { h.next(&mut c) } { Some(x) => 1, None => 0 }
}
