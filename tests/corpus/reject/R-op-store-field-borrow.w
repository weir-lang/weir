// corpus.md §5.L.4 R-op-store-field-borrow ❌ R-Escape

// The clause stores `self.r` through its `&mut` parameter into `s`, which outlives `x` (borrow-liveness monitor). `leak` stores the borrow `self.r` holds into `s`, which outlives the `x` it borrows.
//~ ERROR R-Escape @14
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
effect Leak { tail op leak(dst: &mut S) -> Unit; }
handler H(r: &Int) for Leak { tail leak(dst: &mut S) { dst.r = self.r; } }
fn main() -> Int {
    let z = 0;
    let s = S { r: &z };
    {
        let x = 7;
        with h = H(&x) { h.leak(&mut s) }
    };
    *s.r
}
//| handler H(r: &Int) for Leak { tail leak(dst: &mut S) { dst.r = self.r; } }
//| { let x = 7; with h = H(&x) { h.leak(&mut s) } }; *s.r
