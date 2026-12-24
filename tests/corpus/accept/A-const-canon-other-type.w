// corpus.md §5.K A-const-canon-other-type ✅ each `const` resolves `canon Eq` at a type whose handler reads none, while `Eq`'s handler for `U` reads them all
// Resolution is by exact type (R-Canon clause 5), so `EqU` is reached by no initialiser and is no cycle of W-Const clause 2 (decision 16250): not from `A`'s own `canon Eq<S>`, `B`'s bound, the capability `EqP` takes for `C`, nor `D`'s derived handler's field. Entering every declaration of the trait refused the program, and one whose source left a library body out only when read back from its elaboration. R-const-cycle-through-canon is each at a type whose handler reads the `const`.
//~ OUTCOME value 100
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
struct S: forget copy { n: Int }
struct U: forget copy { n: Int }
handler EqS for Eq<S> { tail eq(__self: &S, o: &S) { (*__self).n == (*o).n } }
handler EqU for Eq<U> { tail eq(__self: &U, o: &U) { if (*__self).n == A { B == 10 } else { if (*o).n == C { D == 1000 } else { false } } } }
canon Eq<S> = EqS;
canon Eq<U> = EqU;
struct P<T: copy>: forget copy { t: T }
handler EqP<T: copy>[Eq: Eq<T>] for Eq<P<T>> { tail eq(__self: &P<T>, o: &P<T>) { Eq.eq(&(*__self).t, &(*o).t) } }
canon<T: copy canon(Eq)> Eq<P<T>> = EqP<T>;
struct Q: forget copy { s: S }
handler EqR<T: reflect struct(Eq)> for Eq<T> { tail eq(__self: &T, o: &T) { comptime for f in fields<T>() { if with e = canon Eq<f> { e.eq(&__self.[f], &o.[f]) } { () } else { return false } }; true } }
canon Eq<Q> = EqR<Q>;
fn same<T: canon(Eq)>(a: &T, b: &T) -> Bool { with e = canon Eq<T> { e.eq(a, b) } }
const A: Int = { let x = S { n: 1 }; if with e = canon Eq<S> { e.eq(&x, &x) } { 1 } else { 2 } };
const B: Int = { let x = S { n: 1 }; if same<S>(&x, &x) { 10 } else { 2 } };
const C: Int = { let x = P<S> { t: S { n: 1 } }; if same<P<S>>(&x, &x) { 100 } else { 2 } };
const D: Int = { let x = Q { s: S { n: 1 } }; if with e = canon Eq<Q> { e.eq(&x, &x) } { 1000 } else { 2 } };
fn main() -> Int { let u = U { n: 1 }; let v = U { n: 100 }; if same<U>(&u, &u) { if same<U>(&v, &v) { v.n } else { 1 } } else { 0 } }
