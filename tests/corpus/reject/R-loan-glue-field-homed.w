// corpus.md §5.S.2 R-loan-glue-field-homed ❌ R-Loan: R-loan-glue-field in a homed holder `S[heap]`: its glue writes through its `&mut n` field, ending the reborrow `&*s.w` read after the `destroy` (hole 6580)
// Unchecked, frozen-referent reports the read of `*r` after the glue wrote `n`.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct P: forget { x: Int }
struct S: destruct { w: &mut Int, h: Box[home] P } drop { *self.w = 5; event("glue") }
fn main[al: Alloc, fr: Free]() -> Int {
    let n = 1;
    let s: S[heap] = S { w: &mut n, h: new[al] P { x: 1 } };
    let r = &*s.w;
    destroy s;
    *r
}
