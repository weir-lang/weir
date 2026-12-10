// corpus.md §5.T R-shape-write-via-handler ❌ R-Loan
// Performing on an instance built with `&mut e` runs a clause that may change `e`'s variant. Since decision 6580 the perform also ends `p`'s loan of `e`, which `h`'s state writes through `&mut e` (R-Loan clause 15), and that ended loan explains `*p`'s lost dependency before its shape does: R-Loan, no longer R-Escape, at `*p`.
//~ ERROR R-Loan @12
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
effect E { tail op clear() -> Unit; }
handler H(mut q: &mut Opt) for E { tail clear() { *self.q = Empty } }
fn main() -> Int {
    let e = Full(4);
    with h = H(&mut e) {
        match &mut e {
            Full(p) => { h.clear(); *p },
            Empty => 0,
        }
    }
}
