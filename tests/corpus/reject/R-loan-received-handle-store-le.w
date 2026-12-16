// corpus.md §5.S.2 R-loan-received-handle-store-le ❌ W-Type: `store_le` writes through the `&mut Slice u8` an `&Rc[heap] V` parameter's payload holds, spelled through the handle (`(*w).v`), and the function loads through the parameter after (found by mutation: `write_through_operand` → `()` survived, decision 7333)
// W-Type rejects the operand `(*w).v`, a copy of the `&mut` out of storage reached past the handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the load: the store's own write (`write_through_operand`, decision 6581) was the only thing that ended the parameter's entry loan, the operand's read ending nothing. Unchecked, frozen-referent reports the load.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
struct V: forget { v: &mut Array[4] u8 }
fn f(w: &Rc[heap] V) -> u32 {
    store_le<u32>(array_view_mut((*w).v), 0usize, 7u32);
    load_le<u32>(array_view(&*(*w).v), 0usize)
}
fn main[al: Alloc]() -> u32 {
    let n = array_repeat(0u8, 4);
    let b = rc[al](V { v: &mut n });
    let x = f(&b);
    destroy b;
    x
}
