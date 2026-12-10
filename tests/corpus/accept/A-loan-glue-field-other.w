// corpus.md §5.S.2 A-loan-glue-field-other ✅ value 7: R-loan-glue-field's neighbour, the glue writing through an `&mut` of another local
// `destroy s` writes `m` through `s.r`, not `n`, so `w = &n` stays live across it (decision 6580).
//~ OUTCOME value 7
struct S: destruct { r: &mut Int } drop { *self.r = 9 }
fn main() -> Int {
    let n = 7;
    let m = 0;
    let s = S { r: &mut m };
    let w = &n;
    destroy s;
    *w
}
