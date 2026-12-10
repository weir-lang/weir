// corpus.md §5.L.4 R-op-result-field-escape ❌ R-Escape

// `get` returns the borrow `self.r` holds; the `with`'s value leaves the block that declares `x` (borrow-liveness monitor). `get` returns the borrow `self.r` holds, a borrow of `x`; the `with`'s value leaves the block that declares `x`.
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
effect Get { tail op get() -> &Int; }
handler H(r: &Int) for Get { tail get() { self.r } }
fn main() -> Int {
    let b = {
        let x = 7;
        with h = H(&x) { h.get() }
    };
    *b
}
//| let b = { let x = 7; with h = H(&x) { h.get() } };
