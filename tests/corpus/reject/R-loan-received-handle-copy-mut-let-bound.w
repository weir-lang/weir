// corpus.md §5.S.2 R-loan-received-handle-copy-mut-let-bound ❌ W-Type: R-loan-received-handle-copy-mut-handed with the `&mut q` let-bound, `let m = &mut q; wmm(m)`; `f` reads through `x` after (hole 7680)
// The callee writes `**m`, reached through `*m`'s `&mut`, the copy `q`, which held the entry loan of `*x`: on Walked7680 the write's chain (`written_levels`, `walked_loans` at each dereference) deferred that loan's end until the call had taken its operands, and the read after was R-Loan; before, only an operand spelled `&mut q` was walked one level down. Found by review (r7600 write audit, p2). Imported under decision 7711: the kernel rejects the copy `q = (*x).r` itself, an `&mut` copied out of storage reached past a handle (K1, W-Type clause 15), the one report (`walked_loans` was deleted with decision 7770). Unchecked, frozen-referent reports the read.
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn wmm(m: &mut &mut Int) -> Unit { **m = 5 }
fn f(x: &Rc[heap] S2) -> Int {
    let q = (*x).r;
    let m = &mut q;
    wmm(m);
    *(*x).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = f(&b);
    destroy b;
    v
}
