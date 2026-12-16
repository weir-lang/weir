// corpus.md §5.S.2 R-loan-state-frozen-field-handle-store ❌ W-Type: a `Array[8] u8` payload, `store_le((*self.h).r, 0, 5u32)` through a non-`mut` state field `h: &Rc[heap] S2`, then `load_le` through it (hole, decision 7369)
// W-Type rejects `store_le`'s operand, a copy of the `&mut` out of storage reached past the handle (W-Type clause 15); R-Loan's line, the store's write through it (`write_through_operand`) ending the instance's shared loan, was deleted with decision 7770.
//~ ERROR W-Type @9
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Array[8] u8 }
effect Poke { tail op poke() -> Int; }
handler HP(h: &Rc[heap] S2) for Poke {
    tail poke() {
        store_le(array_view_mut((*self.h).r), 0, 5u32);
        let w = load_le<u32>(array_view(&*(*self.h).r), 0);
        0
    }
}
fn main[al: Alloc]() -> Int {
    let n = array_repeat(0u8, 8);
    let b = rc[al](S2 { r: &mut n });
    let x = with c = HP(&b) { c.poke() };
    destroy b;
    x
}
