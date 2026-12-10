// corpus.md §5.D R-unbox-borrow-then-use ❌ R-Escape

// A borrow into the payload (`&*b`) depends on `b`; `unbox(b)` moves the payload out and frees the block, so reading `*r` afterwards reads freed storage (object-liveness monitor), as after `destroy b`.
//~ ERROR R-Escape @10
//~ UNCHECKED violation object-liveness
fn main[al: Alloc, fr: Free]() -> Int {
    let b = new[al] (5);
    let r = &*b;
    let x = unbox(b);
    x +% *r
}
//| let b = Box::new(5); let r = &*b; let x = Box::into_inner(b); x + *r
