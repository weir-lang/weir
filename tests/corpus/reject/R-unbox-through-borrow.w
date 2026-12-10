// corpus.md §5.D R-unbox-through-borrow ❌ W-Move

// `unbox` takes the box by value: `*p` of `p: &Box[_] P` or `q: &mut Box[_] P` reads the box out of a borrowed place, which only a copy may (W-Move). Unchecked, the caller's `destroy b` then reaches a block already released (object-liveness monitor).
//~ ERROR W-Move @8
//~ ERROR W-Move @9
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
fn take[fr: Free](p: &Box[_] P) -> P { unbox[fr](*p) }
fn take_mut[fr: Free](q: &mut Box[_] P) -> P { unbox[fr](*q) }
fn main[al: Alloc, fr: Free]() -> Int {
    let b = new[al] P { x: 1 };
    let p = take[fr](&b);
    destroy b;
    p.x
}
//| fn take(p: &Box<P>) -> P { Box::into_inner(*p) }
