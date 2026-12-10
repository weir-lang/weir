// corpus.md §5.S.5 A-owned-cell-mutex ✅ value 3: an owner that changes below an `Rc` sits in a `Mutex` and is replaced in `with_lock`'s callback (decision 7750)
// The form W-Type clause 21 asks for: the callback's `&mut` is exclusive, and no borrow into the box outlives the lock.
//~ OUTCOME value 3
//~ TRACE
struct N: forget { k: Int }
struct P: forget { bx: Mutex[Box[heap] N] }
fn peek[l: Lock](p: &Rc[heap] P) -> Int { l.with_lock(&(**p).bx, |b: &mut Box[heap] N| -> Int { (**b).k }) }
fn refresh[al: Alloc[heap], l: Lock](p: &Rc[heap] P, v: Int) -> Unit {
    l.with_lock(&(**p).bx, |b: &mut Box[heap] N| -> Unit { let old = replace(b, new[al] N { k: v }); destroy old })
}
fn main[al: Alloc, l: Lock]() -> Int {
    let x = rc[al](P { bx: mutex(new[al] N { k: 1 }) });
    let y = rc_clone(&x);
    let a = peek[l](&x);
    refresh[al, l](&y, 2);
    let b = peek[l](&x);
    destroy y;
    destroy x;
    a +% b
}
