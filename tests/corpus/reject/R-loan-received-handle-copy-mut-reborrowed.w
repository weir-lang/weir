// corpus.md §5.S.2 R-loan-received-handle-copy-mut-reborrowed ❌ W-Type: R-loan-received-handle-copy-mut-let-bound with the operand a reborrow, `wmm(&mut *m)`; `f` reads through `x` after (hole 7680)
// `&mut *m` lends `*m`, the place `m` points to: the callee writes `**m` as through `m` itself, reached through the copy `q`'s entry loan of `*x`, which ends once the call has taken its operands; the read after is R-Loan. Unchecked, frozen-referent reports the read. Found by review (r7600 write audit, p2b). Imported from Walked7680 under decision 7711: the kernel rejects the copy `q = (*x).r` itself, an `&mut` copied out of a `Ref`'s storage (K1); unchecked, frozen-referent still reports the read.
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn wmm(m: &mut &mut Int) -> Unit { **m = 5 }
fn f<r: region>(x: &Ref[r] S2) -> Int {
    let q = (*x).r;
    let m = &mut q;
    wmm(&mut *m);
    *(*x).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let ar = arena[al]();
    let b = alloc_ref(ar, S2 { r: &mut n });
    let v = f(&b);
    v
}
