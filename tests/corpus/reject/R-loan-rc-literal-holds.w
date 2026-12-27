// corpus.md §5.K.207 R-loan-rc-literal-holds ❌ R-Loan: a struct literal placed by `rc`, whose first field borrows nothing, holds `&mut n`, and `n` is written while the cell is read
// A literal that `rc`, `alloc_ref` or `gen_new` places is one operand, whatever the number of its fields (decision 16630).
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct Two: forget { a: Int, r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 3;
    let q = rc[al](Two { a: 0, r: &mut n });
    let s = &*(*q).r;
    n = 9;
    let x = *s;
    destroy q;
    x
}
