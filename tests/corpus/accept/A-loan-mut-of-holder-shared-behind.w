// corpus.md §5.S.4 A-loan-mut-of-holder-shared-behind ✅ value 7: R-loan-mut-of-holder-handed's neighbour, `&mut v2` of `v2: &mut &S2` beside `cs = &*(**v2).r`, a borrow through the `&mut` held behind the shared borrow `v1 = &v0`: nothing writes through a shared borrow, so `&mut v2` ends no loan taken past it (decision 13710)
// The `&mut`s an exclusive loan of `v2` lends are those held at `v2` outside every shared borrow (W-Type clause 15): `&mut v1`'s place. Rust accepts it.
//~ OUTCOME value 7
struct S2: forget { r: &mut Int }
fn bump(x: &mut &mut &S2) -> Int { *(***x).r }
fn main() -> Int {
    let n = 7;
    let v0 = S2 { r: &mut n };
    let v1 = &v0;
    let v2 = &mut v1;
    let cs = &*(**v2).r;
    let k = bump(&mut v2);
    let ww = &mut v2;
    let j = *(**ww).r;
    *cs +% k -% j
}
