// corpus.md §5.K.207 R-loan-pool-look-through-ended-borrow ❌ R-Loan: `gen_live(*p, g)` looks at pool `a` through a borrow that the write to `a` ended
// The owner operand of `gen_live` is a use of the borrow it is reached by, as that of `gen_new` is (decision 16632).
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
fn main[al: Alloc]() -> Int {
    let a = pool[al]();
    let g = gen_new(a, 3);
    let p = &a;
    a = a;
    let r = if gen_live(*p, g) { 1 } else { 0 };
    destroy a;
    r
}
