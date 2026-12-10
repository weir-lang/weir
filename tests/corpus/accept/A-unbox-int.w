// corpus.md §5.D A-unbox-int ✅ `unbox[c](b)` moves the payload out of an owned box and frees its block: an `Int`, and a box taken out of a box (value 42)

// `unbox(b)` takes `b: Box[r] T` by value and answers its `T`; the block is released through the `Free` serving `r`, here the innermost in scope, as `destroy b` would, so nothing is left to destroy (docs/research/unbox.md).
//~ OUTCOME value 42
fn main[al: Alloc, fr: Free]() -> Int {
    let b = new[al] (40);
    let x = unbox(b);
    let bb = new[al] (new[al] (2));
    let inner = unbox[fr](bb);
    let y = unbox(inner);
    x +% y
}
//| let x = Box::into_inner(Box::new(40)); let inner = Box::into_inner(Box::new(Box::new(2))); x + Box::into_inner(inner)
