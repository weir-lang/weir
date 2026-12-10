// corpus.md §5.S.2 R-loan-received-handle-copy-mut-handed ❌ W-Type: R-loan-received-handle-copy-struct with the copy `q` of the payload's `&mut` handed by `&mut q` to `wmm`, which writes through `**m`; `f` reads through `x` after (hole 7378)
// W-Type rejects the copy `q = (*[pn] *x).r`, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the read: behind `&mut q` the callee wrote `*q`, reached through the entry loan of `*x` the copy held (`copy_walked`), so that loan ended once the call had taken its operands (`end_walked_behind`); before hole 7378 every loan the operands held was the handing check's, so `wmm(&mut q)` ended nothing. Unchecked, frozen-referent reports the read. spikes/r7100-loan/handle-copy/ row wr-gen-fn-mcap-after.
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn wmm(m: &mut &mut Int) -> Unit { **m = 5 }
fn f<r: region>[pn: Panic](x: &Gen[r] S2) -> Int {
    let q = (*[pn] *x).r;
    wmm(&mut q);
    *(*[pn] *x).r
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let n = 0;
    let pl = pool[al]();
    let b = gen_new(pl, S2 { r: &mut n });
    let v = f[pn](&b);
    destroy pl;
    v
}
