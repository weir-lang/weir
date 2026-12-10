// corpus.md §5.S.2 R-loan-state-frozen-field-handle-borrow ❌ W-Type: in a tail clause, `s = &*self.h` borrows the `Rc` a non-`mut` state field `h: &Rc[heap] S2` borrows, a callee writes through a copy of the `&mut` its payload holds, then `*(*s).r` reads through `s` (hole, decision 7369)
// W-Type rejects the copy `q = (*self.h).r`, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. `&*self.h` once lent no place a write meets (`frozen_field`) though its referent's handle reaches an `&mut`; decision 7369 made it lend `*self` as a `mut` field's borrow does, and R-Loan reported the read through `s` until decision 7770 deleted `frozen_field`'s handle test. Unchecked, frozen-referent fires at the read.
//~ ERROR W-Type @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect Poke { tail op poke() -> Int; }
handler HP(h: &Rc[heap] S2) for Poke {
    tail poke() {
        let s = &*self.h;
        let q = (*self.h).r;
        mzs1(q, 5);
        *(*s).r
    }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let x = with c = HP(&b) { c.poke() };
    destroy b;
    x
}
fn mzs1(h: &mut Int, x: Int) -> Unit { *h = x }
