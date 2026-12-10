// corpus.md §5.S.2 A-loan-received-glue-deep-read ✅ value 0: R-loan-received-glue-deep-copy's neighbour, the payload's `&mut` reborrowed `q = &*(**self.h).r` and only read, the place read after it
// The reborrow of the `&mut` two shared positions below `self` is only read, and the place is read after it: a read ends no loan. Before decision 7711 `q` was a copy `(**self.h).r`, the precision guard of hole 7315's fix, which makes the copy hold every stand-in `*self` reaches; copying an `&mut` out of a handle's payload is W-Type now, and a reader reborrows it `&*`. Value 0.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
struct SG: destruct { h: & &Rc[heap] S2 } drop {
    let z = {
        let q = &*(**self.h).r;
        let t = *q;
        *(**self.h).r +% t
    };
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = {
        let sg = SG { h: &rb };
        destroy sg;
        0
    };
    destroy b;
    v +% n
}
