// corpus.md §5.K.54 R-variant-view-local-replaced ❌ R-Loan: replacing a local while a variant view of it lives ends the view's loan
// A view of a local, not reached through `&`, holds the shared loan `&e` (R-Loan clause 14, decision 11010) and `e`'s variant node: `e = B(2)` ends the loan and retires the node, so the use of the view binder `a` after the store is R-Loan, as a plain payload binder's is. Before decision 11010 the view held no loan and the retired variant node reported it (R-Escape).
//~ ERROR R-Loan @11
enum E: forget copy { A(Int), B(Int) }
fn main() -> Int {
    let e = A(1);
    comptime for v in variants<E>() {
        match &e {
            [v](a) => {
                e = B(2);
                let z = a;
            },
            _ => (),
        }
    };
    0
}
