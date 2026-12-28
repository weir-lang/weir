// corpus.md §5.S.4 R-loan-shared-of-holder-own-reborrow ❌ R-Loan clause 32: `t.q = &mut (*t.w).x` stores into `t` a reborrow through `t.w`, which `t` holds beside it, then `&t` reads both
// Runs clean here (value 82); refused where it is stored (decision 16910). Review r13701-closure2's k08.
//~ ERROR R-Loan @10
//~ UNCHECKED outcome
struct Pt: forget copy { x: Int, y: Int }
struct T: forget { w: &mut Pt, q: &mut Int }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 0;
    let t = T { w: &mut o, q: &mut z };
    t.q = &mut (*t.w).x;
    let r = &t;
    let v = *t.q;
    v +% (*(*r).w).x
}
