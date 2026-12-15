// corpus.md §5.S.2 R-frozen-state-reborrowed-mut-in-rc ❌ R-HandOut, W-Type: R-frozen-rc-reborrowed-mut-in-rc with the stored `&mut` an op result, reborrowed in the clause through the `&mut n` the handler's state holds
// `get` returns `&mut *self.r`, made through the instance's state (`Past::State`); no clause of the instance runs again before the read, so it is as a loan of `n` made outside a handle and `w = &b` freezes `n` (decision 7106). W-Type rejects the write through `(*w).r` (read-only past `&b`, W-Type clause 15); R-Loan's report at the read was deleted with its route past the handle (decision 7770). Unchecked, frozen-referent. Had a clause of `h` been entered between, R-Loan clause 4 would let it write `n` and nothing would be frozen.
//~ ERROR R-HandOut @8
//~ ERROR W-Type @14
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect E { tail op get() -> &mut Int; }
handler H(mut r: &mut Int) for E { tail get() { &mut *self.r } }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let x = with h = H(&mut n) {
        let b = rc[al](S2 { r: h.get() });
        let w = &b;
        *(*w).r = 5;
        let x = *(*w).r;
        destroy b;
        x
    };
    x
}
