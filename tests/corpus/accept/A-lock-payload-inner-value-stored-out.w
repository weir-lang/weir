// corpus.md §5.V A-lock-payload-inner-value-stored-out ✅ R-lock-payload-inner-borrow-stored-out's neighbour: the callback copies the value the payload's borrow points to
// Decision 3725 (HuntLock's NB_in_value).
//~ EVERY value 5
fn main[l: Lock]() -> Int {
    let z = 0;
    { let x = 5; let mu = mutex(&x); l.with_lock(&mu, |c: &mut &Int| -> Unit { let oz = &mut z; *oz = **c }); destroy mu };
    z
}