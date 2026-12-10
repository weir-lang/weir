// corpus.md §5.S.2 R-frozen-rc-reborrowed-mut-in-rc ❌ W-Type: R-loan-handle-rc-holder-write with the stored `&mut` reborrowed past another `Rc`, through the `&mut n` its payload holds
// `&mut *(*q).r` points at `n`, no handle's storage, so it takes the run's stamp (decision 7106) and `w = &b` freezes `n` through `b`'s payload as it would a plain `&mut n` (decision 6701). W-Type rejects the reborrow and the write through `(*w).r` (read-only past a handle or `&`, W-Type clause 15); R-Loan's report at the read was deleted with its route past the handle (decision 7770). Unchecked, frozen-referent at the read. It was quiet while the reborrow took `FREE`.
//~ ERROR W-Type @10
//~ ERROR W-Type @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let q = rc[al](S2 { r: &mut n });
    let b = rc[al](S2 { r: &mut *(*q).r });
    let w = &b;
    *(*w).r = 5;
    let x = *(*w).r;
    destroy b;
    destroy q;
    x
}
