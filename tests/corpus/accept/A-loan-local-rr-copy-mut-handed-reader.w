// corpus.md §5.S.2 A-loan-local-rr-copy-mut-handed-reader ✅ value 0: R-loan-local-rr-copy-mut-handed with `q` a reborrow `&*(**x).r` and `rmm`, which only reads through `**m`; read through `x` after (hole 7680)
// Nothing is written behind `&mut q`: the shared loans `&rb` and `&b` the reborrow holds stay live and the read through `x` after is fine. Walked7680's precision guard, imported under decision 7711: its `q = (**x).r` copied the payload's `&mut` out of the handle, which is W-Type now; a reader reborrows it `&*`.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
fn rmm(m: &mut &Int) -> Int { **m }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let x = &rb;
    let v = {
        let q = &*(**x).r;
        let t = rmm(&mut q);
        *(**x).r +% t
    };
    destroy b;
    v
}
