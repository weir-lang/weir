// corpus.md §5.K.14 A-rc-clone-outlives-original ✅ `rc_clone` of an `Rc` whose original is destroyed first: the clone keeps the referent's origins, not the borrow's

// `rc_clone(&a)` borrows `a` only for the call; its result depends on the referent's origins (the allocation's owner `al`), so `destroy[] a` may end the borrow while `b` is still live. A checker that gave the clone the borrow's origins would reject `destroy[] a` as moving a borrowed `Rc`. Value 1, no trace.
//~ OUTCOME value 1
//~ TRACE
struct P: forget { x: Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = rc[al](P { x: 1 });
    let b = rc_clone(&a);
    destroy[] a;
    let v = b.x;
    destroy[] b;
    v
}
//| struct P: forget { x: Int }
//| fn main() -> Int with Alloc {
//|     let b = { let a = rc(P { x: 1 }); rc_clone(&a) };
//|     b.x
//| }
