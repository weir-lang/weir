// corpus.md §5.S.2 R-loan-lock-past-handle-written-in-callback ❌ R-Loan: a lock's callback writes what the payload borrows, where the mutex lies in an arena and an earlier callback stored the borrow
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
// R-loan-lock-past-handle-keeps writes between the two locks; here the write is inside the second one's callback, which holds the payload.
struct Node: forget { peer: Option<&Int> }
fn main[al: Alloc, l: Lock]() -> Int {
    let z = 5;
    let t = arena[al]();
    let o = alloc_ref(t, mutex(Node { peer: None<&Int>() }));
    l.with_lock(&*o, |p: &mut Node| -> Unit { p.peer = Some<&Int>(&z) });
    l.with_lock(&*o, |p: &mut Node| -> Int { z = 9; match p.peer { Some(q) => *q, None => 0 } }) }
