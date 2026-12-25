// corpus.md §5.S.2 R-loan-local-closure-handed-store-copy ❌ W-Type, R-Loan: a closure handed to `run0` copies the `&mut` in the payload of a handle made in `main`, `x = &b`, and `store_le` writes through the copy; `main` reads through `x` after (hole 7379)
// W-Type rejects the closure's copy of the `&mut` out of the payload past the handle (W-Type clause 15), the first report; what the write ended stays in the captured `hh` (W-ClosureBorrow clause 10). The write landed on `n`, a local the closure captures, which `&b` freezes; a closure recorded only stand-ins for what a received `&mut` points to (`note_landed`), so `store_le(q, …)` recorded nothing until hole 7379's fix recorded captured locals and the handing ended `&b`, R-Loan; that route went with decision 7770. Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @10
//~ ERROR W-Type @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Array[8] u8 }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn main[al: Alloc]() -> Int {
    let n = array_repeat(0u8, 8); let b = rc[al](S2 { r: &mut n }); let x = &b; let hh = x;
    run0(|| -> Unit { let q = (*hh).r; store_le(array_view_mut(q), 0, 5u32); });
    let w = load_le<u32>(array_view(&*(*x).r), 0);
    destroy b;
    0
}
