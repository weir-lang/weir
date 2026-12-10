// corpus.md §5.S.2 R-loan-state-frozen-field-handle-replace ❌ W-Type: R-loan-state-frozen-field-handle-callee with the copy as `replace`'s operand, `replace((*self.h).r, 5)` (hole, decision 7369)
// W-Type rejects `replace`'s operand, a copy of the `&mut` out of storage reached past the handle, as it does a callee's (W-Type clause 15); R-Loan's line, the operand resolved as a callee's (`operand_target`), was deleted with decision 7770.
//~ ERROR W-Type @9
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect Poke { tail op poke() -> Int; }
handler HP(h: &Rc[heap] S2) for Poke {
    tail poke() {
        let o = replace((*self.h).r, 5);
        *(*self.h).r
    }
}

fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let x = with c = HP(&b) { c.poke() };
    destroy b;
    x
}
