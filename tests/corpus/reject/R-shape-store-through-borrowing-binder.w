// corpus.md §5.K.54 R-shape-store-through-borrowing-binder ❌ R-Escape: a store through a payload binder whose enum holds a borrow ends the binder's variant view
// (kills `src/check/places.rs:881:50: replace match guard !self.idx.carries_borrow(t) with true in Checker<'p>::borrow_free_writer`) R-ShapeStable clause 9 exempts the writer only when what it points to holds no borrow; `E` holds one, so `*w = I(4)` retires `w`'s variant node and its use after the store is rejected.
//~ ERROR R-Escape @9
enum E: forget copy { Bp(&Int), I(Int) }
enum Outer: forget copy { A(E), B }
fn main() -> Int {
    let e = A(I(3));
    match &mut e {
        A(w) => { *w = I(4); match &*w { Bp(y) => **y, I(n) => *n } },
        B => 0,
    }
}
