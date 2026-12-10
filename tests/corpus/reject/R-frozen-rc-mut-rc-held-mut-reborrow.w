// corpus.md §5.S.2 R-frozen-rc-mut-rc-held-mut-reborrow ❌ W-Type: a shared reborrow through an `&mut n` held two handles deep (an `Rc` reached through the `&mut` another `Rc`'s payload holds), read after a write through a borrow of the outer holder
// The reborrow form of the loan audit's p54 (decision 7202): `s = &*(*(*b).m).r` passes `b`'s payload, the `&mut inner` held there, `inner`'s payload, then the `&mut n` made outside a handle, so it is a loan of `n` with the run's stamp (decision 7105). W-Type rejects `*(*(*w).m).r = 5` (read-only past a handle, W-Type clause 15), the one report: R-Loan's at `*s` was deleted with its route past handles (decision 7770). Unchecked, frozen-referent.
//~ ERROR W-Type @13
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct S4: forget { m: &mut Rc[heap] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let inner = rc[al](S2 { r: &mut n });
    let b = rc[al](S4 { m: &mut inner });
    let s = &*(*(*b).m).r;
    let w = &b;
    *(*(*w).m).r = 5;
    let x = *s;
    destroy b;
    destroy inner;
    x
}
