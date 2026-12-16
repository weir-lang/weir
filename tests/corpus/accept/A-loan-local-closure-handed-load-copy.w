// corpus.md §5.S.2 A-loan-local-closure-handed-load-copy ✅ value 0: R-loan-local-closure-handed-store-copy with `load_le` reading through a reborrow `q = &*(*hh).r` of the payload's `&mut` in the closure (hole 7379)
// No write lands on `n`, so the closure records nothing and handing it on ends nothing: the read after is `main`'s. Copying the `&mut` out, `q = (*hh).r`, is W-Type since decision 7711.
//~ OUTCOME value 0
struct S2: forget { r: &mut Array[8] u8 }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn main[al: Alloc]() -> Int {
    let n = array_repeat(0u8, 8); let b = rc[al](S2 { r: &mut n }); let x = &b; let hh = x;
    run0(|| -> Unit { let q = &*(*hh).r; let t = load_le<u32>(array_view(q), 0); });
    let w = load_le<u32>(array_view(&*(*x).r), 0);
    destroy b;
    0
}
