// corpus.md §5.S.2 A-loan-result-mut-behind-mut-read-first ✅ value 6: a shared reborrow of the storage behind an `&mut` result, taken through the result and dead before the write through it (decision 5377)
// The neighbour of R-loan-result-mut-behind-mut: `w = &*p` is read before `*p = 5`, so the write ends no live loan; taken through `p`, it ends none of `p`'s (R-Loan clause 14). An independent `&x` there would end the `&mut x` `p` is made through (decision 7182).
fn get(r: &mut &mut Int) -> &mut Int { &mut **r }
fn main() -> Int {
    let x = 1;
    let m = &mut x;
    let p = get(&mut m);
    let w = &*p;
    let a = *w;
    *p = 5;
    a +% *p
}
