// corpus.md §5.K A-store-canon-nested-declared-origins ✅ value 7: a canonical handler's clause hands `put` a borrow of its own local and an `&mut` of another, which `put` stores through the result of its nested trait capability's `mk`, an op declaring that result borrows only its parameter
// `Mk`'s row is stateless, so the nested canonical installation's result borrows neither a state nor what the instance depends on: the store lands in the clause's own local `s`, not in `self` (R-Canon clauses 1, 10; `write_back_owned`'s capability stage). Mutants `replace &= with |=` and `delete !` on that line refused it (decision 15526).
//~ OUTCOME value 7
// --- shared setup ---
effect Mk<Self_> { tail op mk(o: &mut &Int) -> &mut {o} &Int row {}; }
struct X: forget copy { v: Int }
handler Mk__X for Mk<X> shared { tail mk(o: &mut &Int) { o } }
canon Mk<X> = Mk__X;
struct W<T>: forget { t: T }
fn put<T>[m: Mk<T> row {}](s: &mut &Int, v: &Int) -> Unit { let q = m.mk(s); *q = v; () }
handler Mk__W<T: canon(Mk)>[Mk: Mk<T> row {}] for Mk<W<T>> shared {
    tail mk(o: &mut &Int) { { let x = 5; let z = 1; let s = &z; put<T>[Mk](&mut s, &x) }; Mk.mk(o) }
}
canon<T: canon(Mk)> Mk<W<T>> = Mk__W<T>;
fn main() -> Int {
    let a = 7;
    let b = 3;
    let r = &b;
    with h = canon Mk<W<X>> { let q = h.mk(&mut r); *q = &a; };
    *r
}
