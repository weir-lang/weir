// corpus.md §5.S.2 R-loan-received-handle-copy-store-le ❌ W-Type: a closure handed to a callee copies the `&mut` an `&Rc[heap] S2` parameter's payload holds, to a `Array[8] u8`, and stores through the copy with `store_le(&mut *q, 0, 5u32)`; the function loads through the parameter after (hole 7330; base and master accepted it)
// W-Type rejects the copy `q = (*x).r`, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported handing the closure on: the operand `&mut *q` landed on the captured stand-in (`note_landed`) before the store's own write (`write_through_operand`), so handing the closure on ended the entry loan of `*x`. Unchecked, frozen-referent reports the load. spikes/r7100-loan/handle-copy/ row rc-handed-copy-stle-after.
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Array[8] u8 }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn f(x: &Rc[heap] S2) -> Int {
    run0(|| -> Unit { let q = (*x).r; store_le(array_view_mut(&mut *q), 0, 5u32); });
    let w = load_le<u32>(array_view(&*(*x).r), 0);
    0
}
fn main[al: Alloc]() -> Int {
    let n = array_repeat(0u8, 8);
    let b = rc[al](S2 { r: &mut n });
    let v = f(&b);
    destroy b;
    v
}
