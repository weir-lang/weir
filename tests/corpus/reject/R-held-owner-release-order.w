// corpus.md §5.K.4 R-held-owner-release-order ❌ R-Escape: an `Option` holding an arena whose backing is a later local's: the scope's end releases that one first, so the arena's chunks lay in storage already given back
// The last declared goes first (R-Owner clause 13); the check asked each release against the state before any (decision 15985). A `Mutex` of one, and a `return` and a `break` that leave the same scope, are the same. A-held-owner-release-order declares the slot after what its contents borrow.
//~ ERROR R-Escape @14
//~ ERROR R-Escape @21
//~ ERROR R-Escape @26
//~ ERROR R-Escape @35
//~ UNCHECKED violation region-liveness
struct Q: forget copy { x: Int }
fn at_end[al: Alloc]() -> Int {
    let k = None<Arena>();
    let a = arena[al]();
    with a { let b = arena[a.alloc](); let r = alloc_ref(b, Q { x: 1 }); k = Some<Arena>(b) };
    0
}
fn in_mutex[al: Alloc]() -> Int {
    let a0 = arena[al]();
    let k = mutex(a0);
    let a = arena[al]();
    with a { let b = arena[a.alloc](); let r = alloc_ref(b, Q { x: 1 }); k = mutex(b) };
    0
}
fn at_return[al: Alloc]() -> Int {
    let k = None<Arena>();
    let a = arena[al]();
    with a { let b = arena[a.alloc](); let r = alloc_ref(b, Q { x: 1 }); k = Some<Arena>(b) };
    if coin() { return 1 } else { () };
    k = None<Arena>();
    0
}
fn at_break[al: Alloc]() -> Int {
    loop {
        let k = None<Arena>();
        let a = arena[al]();
        with a { let b = arena[a.alloc](); let r = alloc_ref(b, Q { x: 1 }); k = Some<Arena>(b) };
        break 0
    }
}
fn main[al: Alloc]() -> Int { at_end[al]() +% in_mutex[al]() +% at_return[al]() +% at_break[al]() }
