// corpus.md §5.S.2 R-loan-received-handle-copy-struct ❌ W-Type: an `&mut` read out of a received `Gen` node's payload is stored in a struct and written through its field, then read through the parameter (hole 7299)
// W-Type rejects the copy `(*[pn] *x).r` into the struct, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the read: `*h.m = 5` landed past the entry loan of `*x` the struct held, where `*(*[pn] *x).r = 5` does, and ended it. Unchecked, frozen-referent reports the read. spikes/r7100-loan/handle-copy/ row gen-fn-struct-w-after.
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct Hd: forget { m: &mut Int }
fn f<r: region>[pn: Panic](x: &Gen[r] S2) -> Int {
    let h = Hd { m: (*[pn] *x).r };
    *h.m = 5;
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
