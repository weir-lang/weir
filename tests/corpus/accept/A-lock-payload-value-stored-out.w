// corpus.md §5.V A-lock-payload-value-stored-out ✅ R-lock-payload-borrow-stored-out's neighbour: the callback copies the payload's value, not a borrow of it, through the captured `&mut`
// Decision 3725 (HuntLock's NB_value).
//~ EVERY value 1
fn main[l: Lock]() -> Int {
    let z = 0;
    let o = &mut z;
    let m = mutex(1);
    l.with_lock(&m, |c: &mut Int| -> Unit { let po = &mut o; **po = *c });
    destroy m;
    *o
}