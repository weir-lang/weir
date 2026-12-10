// corpus.md §5.W.17 A-canon-terminates-list-descends ✅ R-Canon: hand-written canonical handlers of a `terminates` `Eq` recurse through a list by a field, a `match` binder and a box's contents (decision 3815)
// Every `canon Eq<…>` installation may be any of the four handlers as far as the check knows, so they share one cycle that is not structural (`EqCell` installs at `Int` and `Option<Box[_] Cell>`, types it does not serve inside). Each edge hands `eq` a strict part of what its own `&Self` argument borrows: `&__self.head` and `&__self.tail` (fields), `a` (a by-borrow `match` binder of the payload) and `&**__self` (a box's contents), so the cycle descends the frozen list and ends (R-Canon clause 9). Value true.
//~ OUTCOME value true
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
//| struct Cell { head: Int, tail: Option<Box<Cell> in home> }
//| impl Eq for Cell {
//|     fn eq(&self, o: &Cell) -> Bool {
//|         if self.head.eq(&o.head) { self.tail.eq(&o.tail) } else { false }
//|     }
//| }
