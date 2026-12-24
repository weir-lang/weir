// corpus.md §5.K.184 R-store-referent-type-mutex ❌ R-Store clause 4: the boundary of A-store-referent-type-apart, the slot a `Mutex` payload, stored into under its lock
// The payload is typed as the borrow position `m` points to it.
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
struct Tok: forget { b: Bool, x: Int }
fn touch[l: Lock](m: &Mutex[&Bool], t: &Tok) -> Unit { l.with_lock(m, |c: &mut &Bool| -> Unit { *c = &(*t).b }); }
fn go[l: Lock](m: &Mutex[&Bool]) -> Unit {
    let t = Tok { b: false, x: 4 };
    touch[l](m, &t);
}
fn main[l: Lock]() -> Int {
    let z = true;
    let m = mutex<&Bool>(&z);
    go[l](&m);
    l.with_lock(&m, |c: &mut &Bool| -> Int { if **c { 1 } else { 0 } })
}
