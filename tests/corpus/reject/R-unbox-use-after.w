// corpus.md §5.D R-unbox-use-after ❌ W-Move

// `unbox(b)` moves `b`: destroying it again releases the block a second time (W-Move; object-liveness monitor).
//~ ERROR W-Move @10
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let b = new[al] P { x: 1 };
    let p = unbox(b);
    destroy b;
    p.x
}
//| let b = Box::new(P { x: 1 }); let p = Box::into_inner(b); drop(b); p.x
