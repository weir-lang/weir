// corpus.md §5.S.2 A-escape-self-loan-lock-outside ✅ trace one, leaf: a locked callback stores into its payload a borrow of a value declared outside the mutex, destroyed after it (decision 12634)
// Only a borrow of the payload itself makes the mutex depend on itself (R-Escape clause 4).
//~ TRACE one, leaf
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct Node: destruct { peer: Option<&Leaf> } drop {
    match self.peer {
        Some(l) => if l.d == 1u8 { event("one") } else { event("other") },
        None => (),
    }
}
fn main[lk: Lock]() -> Unit {
    let z = Leaf { d: 1u8 };
    let m = mutex<Node>(Node { peer: None<&Leaf>() });
    lk.with_lock(&m, |p: &mut Node| -> Unit { p.peer = Some<&Leaf>(&z); });
    destroy m;
    destroy z
}
