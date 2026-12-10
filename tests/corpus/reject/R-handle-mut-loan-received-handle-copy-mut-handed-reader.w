// corpus.md §5.S.2 R-handle-mut-loan-received-handle-copy-mut-handed-reader ❌ W-Type: R-loan-received-handle-copy-mut-handed with `rmm`, which only reads through `**m`; `f` reads through `x` after (hole 7378), which nothing observes: rejected all the same
// Formerly A-loan-received-handle-copy-mut-handed-reader, value 0, accepted by R-Loan's precision. Under decision 82 (decision 7711): copying an `&mut` out of storage reached past a handle is rejected (K1); a reader reborrows it `&*`, whether or not anything uses the target afterwards. A `Gen` node admits no borrow (R-GenCheck clause 6), so a reader cannot be handed a reborrow `&*` into it either.
//~ ERROR W-Type @7
struct S2: forget { r: &mut Int }
fn rmm(m: &mut &mut Int) -> Int { **m }
fn f<r: region>[pn: Panic](x: &Gen[r] S2) -> Int {
    let q = (*[pn] *x).r;
    let t = rmm(&mut q);
    *(*[pn] *x).r +% t
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let n = 0;
    let pl = pool[al]();
    let b = gen_new(pl, S2 { r: &mut n });
    let v = f[pn](&b);
    destroy pl;
    v
}
