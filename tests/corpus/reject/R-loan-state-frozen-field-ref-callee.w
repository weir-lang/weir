// corpus.md §5.S.2 R-loan-state-frozen-field-ref-callee ❌ W-Type: R-loan-state-frozen-field-handle-callee with a `Ref` handle, `h: &Ref[r] S2` (hole, decision 7369)
// Any handle: W-Type rejects the copy of the `&mut` out of the `Ref`'s payload as out of the `Rc`'s (W-Type clause 15); R-Loan's line, the holder of the `Ref` lying in `*self` (`handle_holder`), was deleted with decision 7770.
//~ ERROR W-Type @9
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect Poke { tail op poke() -> Int; }
handler HP<r: region>(h: &Ref[r] S2) for Poke {
    tail poke() {
        mzs1((*self.h).r, 5);
        *(*self.h).r
    }
}
fn mzs1(h: &mut Int, x: Int) -> Unit { *h = x }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let ar = arena[al]();
    let b = alloc_ref(ar, S2 { r: &mut n });
    with c = HP(&b) { c.poke() }
}
