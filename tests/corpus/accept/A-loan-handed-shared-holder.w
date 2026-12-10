// corpus.md §5.S.2 A-loan-handed-shared-holder ✅ value 3: R-loan-handed-mut-field's neighbour, a value reaching `q`'s `&mut n` only through a shared borrow, with no glue, handed on by value: nothing it reaches is written, so `w = &q` stays live across the call
// `P` holds `&q`, which freezes `q` and the `&mut n` in it (W-Type clause 15), and has no drop glue: the callee writes nothing through it, so the call ends no loan (R-Loan clause 15, `handed`) and `*(*w).r` reads 3 (decision 6582).
//~ OUTCOME value 3
struct Q: forget { r: &mut Int }
struct P: forget { q: &Q }
fn take(p: P) -> Unit { () }
fn main() -> Int {
    let n = 3;
    let q = Q { r: &mut n };
    let w = &q;
    let p = P { q: &q };
    take(p);
    *(*w).r
}
