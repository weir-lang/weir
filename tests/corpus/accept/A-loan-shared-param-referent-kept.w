// corpus.md §5.K.206 A-loan-shared-param-referent-kept ✅ R-Loan: a reborrow of what a `&` parameter points to, held beside a received `&mut` in one struct, survives a write through that `&mut`: storage reached through `&` alone is frozen, so the write lands elsewhere (W-Type clause 15)
// `s.a` borrows `*q`, which only `&` reaches; `*s.m = 5` writes what `p` points to, which no shared borrow here may be (R-Loan clause 11), so the shared loan `&*q` lives on and `*s.a` reads 2. Value 2 (decision 10864; kills `delete !` in `Ctx::received_mut`, which counts storage reached through `&` as storage a received `&mut` may point to).
//~ OUTCOME value 2
struct S: forget { a: &Int, m: &mut Int }
fn f(p: &mut Int, q: &Int) -> Int {
    let s = S { a: &*q, m: p };
    *s.m = 5;
    *s.a
}
fn main() -> Int { let x = 1; let y = 2; f(&mut x, &y) }
