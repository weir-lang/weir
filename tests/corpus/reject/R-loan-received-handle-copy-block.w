// corpus.md §5.S.2 R-loan-received-handle-copy-block ❌ W-Type: an `&mut` read out of a received `Ref`'s payload by a block is written, then read through the parameter (hole 7299)
// W-Type rejects the copy the block yields, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the read: the copy held the entry loan of `*x`, which its write ended where the place-spelled write does. Unchecked, frozen-referent reports the read. spikes/r7100-loan/handle-copy/ row ref-fn-block-w-after.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn f<r: region>(x: &Ref[r] S2) -> Int {
    let q = { (*x).r };
    *q = 5;
    *(*x).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let ar = arena[al]();
    let b = alloc_ref(ar, S2 { r: &mut n });
    f(&b)
}
