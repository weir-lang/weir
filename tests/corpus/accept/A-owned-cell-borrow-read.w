// corpus.md §5.S.5 A-owned-cell-borrow-read ✅ value 4: a callee lends a borrow into a `Box` field of an `Rc` payload and nothing writes the box (decision 7750)
// Neighbour of R-owned-cell-rc-box-replace: borrowing into an owner below a handle stays allowed (`peek(&self) -> &Int`); only the write that would free it is refused.
//~ OUTCOME value 4
//~ TRACE
struct N: forget { k: Int }
struct P: forget { bx: Box[heap] N, w: Int }
fn peek(p: &Rc[heap] P) -> &Int { &(*(**p).bx).k }
fn main[al: Alloc]() -> Int {
    let x = rc[al](P { bx: new[al] N { k: 4 }, w: 0 });
    let y = rc_clone(&x);
    let s = peek(&y);
    let r = *s;
    destroy y;
    destroy x;
    r
}
