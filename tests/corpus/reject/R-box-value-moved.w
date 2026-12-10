// corpus.md §5.D R-box-value-moved ❌ W-Move

// `new[al] (p)` moves `p` into the box, as passing it to a call would: reading `p.x` afterwards reads a moved value.
//~ ERROR W-Move @10
//~ UNCHECKED violation object-liveness
struct P: destruct { x: Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let p = P { x: 1 };
    let b = new[al] (p);
    let y = p.x;
    destroy b;
    y
}
//| let p = P { x: 1 }; let b = Box::new(p); p.x
