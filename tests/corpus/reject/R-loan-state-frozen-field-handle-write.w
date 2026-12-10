// corpus.md §5.S.2 R-loan-state-frozen-field-handle-write ❌ R-SharedState, W-Type: a tail clause writes through the `&mut` an `Rc` payload holds, reached through a state field `h: &Rc[heap] S2` not declared `mut`, then reads it; the write is R-SharedState's by the declaration and W-Type's, the `&mut` read-only past the handle (found by mutation: `borrow_target`'s `self_field` guard, decision 7335; R-Loan from decision 7369 until decision 7770)
// W-Type rejects the write, an `&mut` reached through the `Rc` being read-only there (W-Type clause 15). Until decision 7770, `frozen_field`'s handle test made the non-`mut` field lend `*self`, the `Rc`'s payload reaching an `&mut`, so the write ended the instance's shared loan `&*self` and R-Loan reported the read; the same write through a copy (R-loan-state-frozen-field-handle-callee) is W-Type's alone, at the copy. Unchecked, frozen-referent fires at the read. Witness: spikes/r7100-entry/l-state-rc.w.
//~ ERROR R-SharedState @10
//~ ERROR W-Type @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect Poke { tail op poke() -> Int; }
handler HP(h: &Rc[heap] S2) for Poke {
    tail poke() {
        *(*self.h).r = 5;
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
