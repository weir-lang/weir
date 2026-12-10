// corpus.md §5.D A-box-value-struct-box ✅ `new[c] (h)` boxes a struct value holding a box: a field step reaches through both boxes, and `destroy` runs the glue of what the inner box holds once (value 7, trace `drop`)

// `h` is a `H` built before the allocation and moved in by `new[al] (h)`; `b.inner.x` auto-derefs the outer box and the inner one. `destroy b` destroys the `H` (its glue destroys the inner box, whose `G` runs its `drop`), then frees the outer box.
//~ OUTCOME value 7
//~ TRACE drop
struct G: destruct { x: Int } drop { event("drop") }
struct H: destruct { inner: Box[heap] G }
fn main[al: Alloc, fr: Free]() -> Int {
    let h = H { inner: new[al] G { x: 7 } };
    let b = new[al] (h);
    let x = b.inner.x;
    destroy b;
    x
}
//| let h = H { inner: new G { x: 7 } }; let b = Box::new(h); b.inner.x   // dropped at the block's end
