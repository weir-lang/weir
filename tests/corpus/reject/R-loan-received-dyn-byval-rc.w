// corpus.md §5.S.2 R-loan-received-dyn-byval-rc ❌ W-Type: a `dyn` literal receiving by value an `S { h: &Rc[heap] S2 }` writes through the `&mut` the `Rc` holds, then reads it through `x.h` (hole 7132: G4)
// A `dyn` literal is checked as a closure literal by value: W-Type rejects the write through the `&mut` past the handle (W-Type clause 15), the one report; R-Loan's at the read, the write ending the loan `x.h` held from the caller, went with decision 7770. Unchecked, frozen-referent reports the read. Witness: spikes/r7100-entry/s-dyn-vRc.w (cell G4, spikes/r7100-entry/entry-audit.md).
//~ ERROR W-Type @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct S: forget { h: &Rc[heap] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let d = dyn[al] |x: S| -> Int {
        *(*x.h).r = 5;
        *(*x.h).r
    };
    let v = d(S { h: &b });
    destroy[al] d;
    destroy b;
    v
}
