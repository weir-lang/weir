// corpus.md §5.L.4 R-handler-ctor-borrow-destroyed ❌ R-Escape

// `h`'s state borrows `x.x`; the body destroys `x` and performs (object-liveness monitor). `h` holds a borrow of `x.x` in its state; the body destroys `x` and then performs, so the clause reads freed storage.
//~ ERROR R-Escape @11
//~ UNCHECKED violation object-liveness
effect Get { tail op get() -> Int; }
struct P: forget { x: Int }
handler H(r: &Int) for Get { tail get() { *self.r } }
fn main[al: Alloc, fr: Free]() -> Int {
    let x = new[al] P { x: 7 };
    with h = H(&x.x) { destroy x; h.get() }
}
//| handler H(r: &Int) for Get { tail get() { *self.r } }
//| with h = H(&x.x) { destroy x; h.get() }
