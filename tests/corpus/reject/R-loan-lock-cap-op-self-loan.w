// corpus.md §5.K R-loan-lock-cap-op-self-loan ❌ R-Escape: a function locks the `&Mutex` its capability's op hands out and stores a borrow of the payload into the payload; `main` destroys the mutex, whose glue reads it
// The payload ends with the lock wherever its mutex lies (W-ClosureBorrow clause 9; decision 16240), so the store is reported; decision 15317 judged the function's seam (Build2Review's k_cap_op). Borrow-liveness monitor.
//~ ERROR R-Escape @34
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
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

struct S: destruct {
    a: Leaf,
    x: Node,
}

effect E {
    tail op mm() -> &Mutex[S];
}

handler H(m: &Mutex[S]) for E {
    tail mm() { self.m }
}

fn tie[E: E, Lock: Lock]() -> Unit {
    Lock.with_lock(E.mm(), |p: &mut S| -> Unit {
        p.x.peer = Some<&Leaf>(&p.a);
    })
}

fn main[Lock: Lock]() -> Unit {
    let m = mutex<S>(S { a: Leaf { d: 1u8 }, x: Node { peer: None<&Leaf>() } });
    with __h1 = H(&m) { tie[__h1, Lock]() };
    destroy m
}
