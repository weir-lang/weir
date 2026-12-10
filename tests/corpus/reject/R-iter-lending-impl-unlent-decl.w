// corpus.md §5.W.17 R-iter-lending-impl-unlent-decl ❌ R-HandOut: a canonical impl of a trait whose `next` declares an unlent result (`Option<T>`) hands out a borrow of its receiver at `T = &Int`, which the declaration does not admit, so a generic consumer that destroys its iterator after the pull would keep a dangling item (decision 4094)
// `Some(&__self.n)` borrows the perform site's `&mut` referent, the frame (R-HandOut clause 7); `first` relies on the declaration and destroys `j` with the item live. Unchecked, `*p` reads `j`'s storage after its scope ended.
//~ ERROR R-HandOut @7
//~ UNCHECKED violation borrow-liveness
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Cell: destruct { n: Int } drop { event("drop") }
handler Iter__Cell for Iter<Cell, &Int> { tail next(__self: &mut Cell) { Some<&Int>(&__self.n) } }
canon Iter<Cell, &Int> = Iter__Cell;
fn first<I, T>[it: Iter<I, T> row {diverge}](i: I) -> Option<T> {
    let j = i;
    let r = it.next(&mut j);
    destroy j;
    r
}
fn main() -> Int {
    let r = with it = canon Iter<Cell, &Int> { first<Cell, &Int>[it](Cell { n: 5 }) };
    match r { Some(p) => *p, None => 0 }
}
