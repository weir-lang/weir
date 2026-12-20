// corpus.md §5.L.4 R-store-lock-rc-clone-own ❌ R-Store, R-Escape: a borrow stored under `with_lock` into the `Mutex` of an `Rc` cell, whose other copy outlives the borrowed value and whose glue reads it
// The payload lies in the `Rc` cell, as an assignment to `(*r1).peer` would: R-Store clause 2 refuses a borrow there, every copy of the handle reaching it (decision 14881). Unchecked, `r2`'s last destroy runs glue reading the destroyed `b`.
//~ ERROR R-Store @23
//~ ERROR R-Escape @28
//~ UNCHECKED violation object-liveness
struct Leaf: destruct {
    d: u8,
} drop { event("leaf") }

struct Node: destruct {
    peer: Option<&Leaf>,
} drop {
    match self.peer {
        Some(l) => { if l.d == 1u8 { event("one") } else { event("other") } },
        None => (),
    }
}

fn main[Alloc: Alloc, Free: Free, Lock: Lock]() -> Unit {
    let b = Leaf { d: 1u8 };
    let r1 = rc[Alloc](mutex<Node>(Node { peer: None<&Leaf>() }));
    let r2 = rc_clone(&r1);
    Lock.with_lock(&*r1, |p: &mut Node| -> Unit {
        p.peer = Some<&Leaf>(&b);
    });
    destroy r1;
    destroy b;
    destroy r2
}
