// corpus.md §5.V R-loan-mut-reborrow-cursor ❌ R-Loan: a cursor that moved on in one branch may still be the parameter itself, so a write through it ends a borrow of the parameter's field (decision 16246)
// The pointer beside A-loan-mut-reborrow-past-param's whose type is the parameter's own.
//~ ERROR R-Loan @10
// --- shared setup ---
struct L: forget { next: &mut L, v: Int }
fn go(l: &mut L) -> Int {
    let cur = l;
    let k = &mut (*cur).v;
    if coin() { cur = &mut *(*cur).next; } else { () };
    (*cur).v = 5; *k
}
fn main() -> Int { 0 }
