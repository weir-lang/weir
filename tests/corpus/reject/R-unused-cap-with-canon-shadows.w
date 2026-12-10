// corpus.md §5.K.203 R-unused-cap-with-canon-shadows ❌ R-UnusedCap × a `with … = canon` binder: a capability parameter shadowed by a canonical installation of the same name, whose body performs only on that installation, is unused
// `f`'s `c: Eq<Int>` is never performed on: the body's `c.eq(&x, &x)` names the capability `with c = canon Eq<Int>` binds, which scopes over the body only (`named_in` binds it there), so the parameter is R-UnusedCap.
//~ ERROR R-UnusedCap @7
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqI for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqI;
fn f[c: Eq<Int>]() -> Bool { let x = 1; with c = canon Eq<Int> { c.eq(&x, &x) } }
fn main() -> Int { with c = canon Eq<Int> { if f[c]() { 1 } else { 0 } } }
