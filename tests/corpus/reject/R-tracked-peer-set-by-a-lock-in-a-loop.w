// corpus.md §5.K.207 R-tracked-peer-set-by-a-lock-in-a-loop ❌ R-Escape, R-RegionRef, R-Store: in a loop, a lock's callback puts a borrow of a tracked region's storage in a node of that region, whose glue reads it, and one of a local in the payload of an `Arc`
// Found by rewriting the corpus: the self-hosted check knew the callback of a lock in a loop by what a first walk of the loop had numbered.
//~ ERROR R-RegionRef @12
//~ ERROR R-Store @21
//~ ERROR R-Escape @21
//~ UNCHECKED violation object-liveness
fn main[al: Alloc, lk: Lock]() -> Unit {
    loop {
        let t = tracked_arena[al]();
        let o = alloc_ref(t, mutex<Node>(Node { peer: None<&Leaf>() }));
        let b = alloc_ref(t, Leaf { d: 1u8 });
        lk.with_lock(&*o, |p: &mut Node| -> Unit { p.peer = Some<&Leaf>(&*b); });
        destroy t;
        break
    }
}
fn cell[al: Alloc, lk: Lock]() -> Unit {
    let r = arc[al](mutex<Option<&Int>>(None<&Int>()));
    loop {
        let x = 1;
        lk.with_lock(&*r, |p: &mut Option<&Int>| -> Unit { *p = Some<&Int>(&x); });
        break
    };
    destroy r
}
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct Node: destruct { peer: Option<&Leaf> } drop {
    match self.peer { Some(l) => if l.d == 1u8 { event("one") } else { event("other") }, None => () }
}
