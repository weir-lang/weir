// corpus.md §5.K A-store-cap-state-canon-nested ✅ value 0: a canonical handler's clause hands a borrow of its own local to `put`, which stores it through the result of its nested trait capability's `mk`, an op taking no borrow
// A canonical handler's nested trait capability is a canonical installation of a handler without fields, and `Mk`'s row is stateless, so the op's result borrows neither a state nor what the instance depends on, and nothing lands there (R-Canon clauses 1, 10; `write_back_owned`'s capability stage; decision 15320).
//~ OUTCOME value 0
// --- shared setup ---
effect Mk<Self_> { tail op mk(o: Option<&mut &Int>) -> &mut &Int row {}; }
struct X: forget copy { v: Int }
handler Mk__X for Mk<X> shared {
    tail mk(o: Option<&mut &Int>) {
        match o {
            Some(p) => p,
            None => loop { () },
        }
    }
}
canon Mk<X> = Mk__X;
struct W<T>: forget { t: T }
fn put<T>[m: Mk<T> row {}](v: &Int) -> Unit { let q = m.mk(None<&mut &Int>()); *q = v; () }
handler Mk__W<T: canon(Mk)>[Mk: Mk<T> row {}] for Mk<W<T>> shared {
    tail mk(o: Option<&mut &Int>) { { let x = 5; put<T>[Mk](&x) }; Mk.mk(o) }
}
canon<T: canon(Mk)> Mk<W<T>> = Mk__W<T>;
fn main() -> Int { 0 }
