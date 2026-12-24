// corpus.md §5.K R-const-cycle-through-canon ❌ W-Const: each `const`'s initialiser resolves `canon Eq` to a handler that reads it: at a type it names, through a bound, a nested capability, a derived handler's field
// (kills `src/check/index.rs: replace Index<'p>::canon_table -> CanonTable<'p> with Default::default()`; decision 10355) The `canon` declaration an installation resolves to is an edge of the `const` graph (W-Const clause 2; decision 16250), so a cycle closed through one is found: `A` by `canon Eq<S1>`, `B` by `same<S2>`'s bound, `C` by the capability `EqP` takes at `S3`, `D` by `EqR`'s reflected field of type `S4`. A-const-canon-other-type is each at a type whose handler reads none. The mutant handed the checker's graph no canon table and accepted the program. Static only.
//~ ERROR W-Const @28
//~ ERROR W-Const @29
//~ ERROR W-Const @30
//~ ERROR W-Const @31
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
struct S1: forget copy { n: Int }
struct S2: forget copy { n: Int }
struct S3: forget copy { n: Int }
struct S4: forget copy { n: Int }
handler Eq1 for Eq<S1> { tail eq(__self: &S1, o: &S1) { (*__self).n == A } }
handler Eq2 for Eq<S2> { tail eq(__self: &S2, o: &S2) { (*__self).n == B } }
handler Eq3 for Eq<S3> { tail eq(__self: &S3, o: &S3) { (*__self).n == C } }
handler Eq4 for Eq<S4> { tail eq(__self: &S4, o: &S4) { (*__self).n == D } }
canon Eq<S1> = Eq1;
canon Eq<S2> = Eq2;
canon Eq<S3> = Eq3;
canon Eq<S4> = Eq4;
struct P<T: copy>: forget copy { t: T }
handler EqP<T: copy>[Eq: Eq<T>] for Eq<P<T>> { tail eq(__self: &P<T>, o: &P<T>) { Eq.eq(&(*__self).t, &(*o).t) } }
canon<T: copy canon(Eq)> Eq<P<T>> = EqP<T>;
struct Q: forget copy { s: S4 }
handler EqR<T: reflect struct(Eq)> for Eq<T> { tail eq(__self: &T, o: &T) { comptime for f in fields<T>() { if with e = canon Eq<f> { e.eq(&__self.[f], &o.[f]) } { () } else { return false } }; true } }
canon Eq<Q> = EqR<Q>;
fn same<T: canon(Eq)>(a: &T, b: &T) -> Bool { with e = canon Eq<T> { e.eq(a, b) } }
const A: Int = { let x = S1 { n: 1 }; if with e = canon Eq<S1> { e.eq(&x, &x) } { 1 } else { 2 } };
const B: Int = { let x = S2 { n: 1 }; if same<S2>(&x, &x) { 1 } else { 2 } };
const C: Int = { let x = P<S3> { t: S3 { n: 1 } }; if same<P<S3>>(&x, &x) { 1 } else { 2 } };
const D: Int = { let x = Q { s: S4 { n: 1 } }; if with e = canon Eq<Q> { e.eq(&x, &x) } { 1 } else { 2 } };
fn main() -> Int { 0 }
