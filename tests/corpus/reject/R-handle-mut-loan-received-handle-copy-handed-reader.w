// corpus.md §5.S.2 R-handle-mut-loan-received-handle-copy-handed-reader ❌ W-Type: R-loan-received-handle-copy-handed-arg's former neighbour, the callee only reads through the `&mut` it is given, which nothing observes: rejected all the same
// Formerly A-loan-received-handle-copy-handed-reader, value 4, accepted by R-Loan's precision. Under decision 82 (decision 7711): copying an `&mut` out of storage reached past a handle is rejected (K1); a reader reborrows it `&*`, whether or not anything uses the target afterwards. A `Gen` node admits no borrow (R-GenCheck clause 6), so a reader cannot be handed a reborrow `&*` into it either.
//~ ERROR W-Type @8
struct S2: forget { r: &mut Int }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn rd(h: &mut Int) -> Int { *h }
fn f<r: region>[pn: Panic](h: &Gen[r] S2) -> Int {
    run0(|| -> Unit { let t = rd((*[pn] *h).r); });
    *(*[pn] *h).r +% *(*[pn] *h).r
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let n = 2;
    let pl = pool[al]();
    let b = gen_new(pl, S2 { r: &mut n });
    let v = f[pn](&b);
    destroy pl;
    v
}
