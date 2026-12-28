// corpus.md §5.S.2 R-escape-self-reborrow-destroy-homed ❌ R-Loan: R-escape-self-reborrow-destroy-glue in a homed holder `S[heap]`, the pair stored through `&mut s` (decisions 13430, 12631)
// The glue writes `*self.w` and reads `*self.p`, which borrows through it. Unchecked, frozen-referent reports the read. Since decision 16910 the store itself is refused (R-Loan clause 32).
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct Pt: destruct { x: Int, y: Int }
struct P: forget { x: Int }
struct S: destruct { p: &Int, w: &mut Pt, h: Box[home] P } drop { (*self.w).x = 5; event("glue"); let _k = *self.p; () }
fn main[al: Alloc, fr: Free]() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 0;
    let s: S[heap] = S { p: &z, w: &mut o, h: new[al] P { x: 1 } };
    let r = &mut s;
    (*r).p = &(*(*r).w).x;
    destroy s;
    destroy o;
    1
}
