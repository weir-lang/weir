// corpus.md §5.V A-loan-mut-reborrow-past-param ✅: a reborrow of a borrow taken past a parameter's field lends what that one lends: the parameter's other field is written beside it (decision 16246)
// `s` lends `*it.s` and holds `*it` it went through; `t` and `u`, taken through it, lend no more. R-loan-mut-reborrow-cursor is the pointer that may still be the parameter itself.
//~ OUTCOME value 6
// --- shared setup ---
struct It: forget { s: &mut Int, i: Int }
fn go(it: &mut It) -> Int {
    let s = &mut *it.s;
    let t = &mut *s;
    let u = &mut *t;
    it.i = 2;
    *u = 4;
    *it.s +% it.i
}
fn main() -> Int { let k = 1; let it = It { s: &mut k, i: 1 }; go(&mut it) }
