// corpus.md §5.W.17 R-canon-terminates-rebound-receiver ❌ R-Canon: A-canon-terminates-list-descends with `__self` bound again in `EqCell`'s clause: the new binder is not the clause's parameter, so its edges descend nothing (decisions 3815, 3853)
// `let __self = o;` makes `&__self.tail` a part of `*o` here, which also ends; but R-Canon clause 9 follows names by binder (decision 3853), and the `__self` the performs name is the `let`'s, which holds `o`, not a borrow of a place under the first parameter. `EqCell`'s edges are then neither structural nor descending, and the shared cycle need not end: every declaration on it is R-Canon (clauses 6 and 9, through clause 3). Static only: the run ends with value true.
//~ ERROR R-Canon @12
//~ ERROR R-Canon @27
//~ ERROR R-Canon @37
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler EqBox<T>[e: Eq<T>] for Eq<Box[_] T> {
    tail eq(__self: &Box[_] T, o: &Box[_] T) { e.eq(&**__self, &**o) }
}
canon<T: canon(Eq)> Eq<Box[_] T> = EqBox<T>;
handler EqOption<T>[e: Eq<T>] for Eq<Option<T>> {
    tail eq(__self: &Option<T>, o: &Option<T>) {
        match &*__self {
            Some(a) => match &*o {
                Some(b) => e.eq(a, b),
                None => false,
            },
            None => match &*o {
                Some(b) => false,
                None => true,
            },
        }
    }
}
canon<T: canon(Eq)> Eq<Option<T>> = EqOption<T>;
struct Cell: destruct { head: Int, tail: Option<Box[home] Cell> }
handler EqCell for Eq<Cell> {
    tail eq(__self: &Cell, o: &Cell) {
        let __self = o;
        if with h = canon Eq<Int> { h.eq(&__self.head, &o.head) } {
            with h = canon Eq<Option<Box[_] Cell>> { h.eq(&__self.tail, &o.tail) }
        } else { false }
    }
}
canon Eq<Cell> = EqCell;
fn same<T>[Eq: Eq<T>](x: &T, y: &T) -> Bool within realtime { Eq.eq(x, y) }
fn main[al: Alloc, fr: Free]() -> Bool {
    let l = Cell { head: 1, tail: Some<Box[heap] Cell>(new[al] Cell { head: 2, tail: None<Box[heap] Cell> }) };
    let m = Cell { head: 1, tail: Some<Box[heap] Cell>(new[al] Cell { head: 2, tail: None<Box[heap] Cell> }) };
    let r = with h = canon Eq<Cell> { same<Cell>[h](&l, &m) };
    destroy l;
    destroy m;
    r
}
