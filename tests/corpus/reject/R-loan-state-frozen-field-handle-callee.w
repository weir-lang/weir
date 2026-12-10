// corpus.md §5.S.2 R-loan-state-frozen-field-handle-callee ❌ W-Type: a tail clause hands `(*self.h).r`, the `&mut` an `Rc` payload holds, reached through a state field `h: &Rc[heap] S2` not declared `mut`, to a callee that writes through it, then reads it through `self.h` (hole, found by mutation: store-to-helper@holder of R-loan-state-frozen-field-handle-write, mutant 57439; decision 7369)
// W-Type rejects the operand, a copy of the `&mut` out of storage reached past the handle (W-Type clause 15), the one report. The operand is no plain write to state (R-SharedState clause 1); R-Loan judged it as `let q = (*self.h).r; mzs1(q, 5)`, the write landing past the handle at `*self` and ending the instance's shared loan `&*self`, until decision 7770 deleted that route. Before decision 7369, `borrow_target` took a non-`mut` shared field for frozen (`frozen_field`), lending no place a write meets, though the `Rc` in its referent reaches an `&mut` (`handle_mut_borrow`), so the holder of the handle (`handle_holder`) named no storage and the write landed nowhere. Unchecked, frozen-referent fires at the read. Witness: spikes/r7100-loan/mutate-findings/m57439-min.w.
//~ ERROR W-Type @9
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect Poke { tail op poke() -> Int; }
handler HP(h: &Rc[heap] S2) for Poke {
    tail poke() {
        mzs1((*self.h).r, 5);
        *(*self.h).r
    }
}
fn mzs1(h: &mut Int, x: Int) -> Unit { *h = x }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let x = with c = HP(&b) { c.poke() };
    destroy b;
    x
}
