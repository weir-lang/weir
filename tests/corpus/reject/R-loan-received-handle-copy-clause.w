// corpus.md §5.S.2 R-loan-received-handle-copy-clause ❌ W-Type, R-Spawn: a clause copies the `&mut` its `&Rc[heap] S2` parameter's payload holds and writes through the copy, then reads through the parameter (hole 7299)
// W-Type rejects the copy `q = (*x).r`, an `&mut` copied out of storage reached past the handle (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the read: a clause received its parameter as a function does (`receive`, `Home::Frame`), so the copy held the entry loan and its write ended it. Unchecked, frozen-referent reports the read. spikes/r7100-loan/handle-copy/ row rc-clause-copy-w-after.
//~ ERROR W-Type @10
//~ ERROR R-Spawn @18
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect Poke { tail op poke(x: &Rc[heap] S2) -> Int; }
handler HP for Poke {
    tail poke(x: &Rc[heap] S2) {
        let q = (*x).r;
        *q = 5;
        *(*x).r
    }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = with c = HP { c.poke(&b) };
    destroy b;
    v
}
