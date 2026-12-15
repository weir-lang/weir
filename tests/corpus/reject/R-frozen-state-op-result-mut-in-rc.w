// corpus.md §5.S.2 R-frozen-state-op-result-mut-in-rc ❌ R-HandOut, W-Type: an op result `&mut self.x` of an exclusive instance stored in an `Rc`, written and read through `w = &b` (the loan audit's p42)
// W-Type rejects the write through `(*w).r`, an `&mut` reached past `&b` (design decision 82). Unchecked, the result is a borrow of `h`'s own state made in an activation no clause of `h` has followed, so it leads out of the `Rc` as an `&mut` made outside a handle does (decision 7106) and `w` freezes `h`'s field `x`: frozen-referent at the read (decision 7842). Before, handler state was handle storage no borrow froze and the run ended `value 5` (decision 7108 (1)).
//~ ERROR R-HandOut @8
//~ ERROR W-Type @13
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect E { tail op get() -> &mut Int; }
handler H(mut x: Int) for E { tail get() { &mut self.x } }
fn main[al: Alloc]() -> Int {
    with h = H(0) {
        let b = rc[al](S2 { r: h.get() });
        let w = &b;
        *(*w).r = 5;
        let x = *(*w).r;
        destroy b;
        x
    }
}
