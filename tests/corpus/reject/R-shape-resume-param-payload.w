// corpus.md §5.T R-shape-resume-param-payload ❌ R-ShapeStable, R-Loan
// A `resume` value may not borrow into the payload of what a clause parameter points to (R-ShapeStable clause 6): no write at the perform site would end it. Inside Kernel W₄, where `check₂` gave a payload binder of a parameter's referent no variant node (`ext`, `frame`), so the `resume` value went unchecked and the run read a replaced variant (decision 697).
//~ ERROR R-ShapeStable @8
//~ ERROR R-Loan @15
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
effect E { linear op pick(o: &Opt, d: &Int) -> &Int; }
handler H for E { linear pick(o: &Opt, d: &Int) cont k { match &*o { Full(p) => resume k(p), Empty => resume k(d) } } }
fn main() -> Int {
    let e = Full(4);
    let z = 0;
    with h = H {
        let r = h.pick(&e, &z);
        e = Empty;
        *r
    }
}
