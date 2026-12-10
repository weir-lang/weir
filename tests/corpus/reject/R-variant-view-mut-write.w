// corpus.md §5.W.17 R-variant-view-mut-write ❌ R-Loan

// Through `&mut x` the view `p` holds the exclusive loan `&mut x` (R-Loan clause 14, decision 11010) and `x`'s variant node (W-FieldLoop clause 6, decision 504): `x = B(2)` ends the loan and retires the node, so borrowing its payload field after it is R-Loan, as for a payload binder of a plain `match &mut x`. Before decision 11010 the view held no loan and the retired node reported it (R-Escape). Static only.
// --- shared setup ---
enum E: forget copy { A(Int), B(Int) }
// --- case ---
//~ ERROR R-Loan @14
fn main() -> Int {
    let x = A(1);
    comptime for v in variants<E>() {
        match &mut x {
            [v](p) => {
                x = B(2);
                comptime for f in v.fields() { let r = &p.[f]; () }
            },
            _ => (),
        }
    };
    0
}
