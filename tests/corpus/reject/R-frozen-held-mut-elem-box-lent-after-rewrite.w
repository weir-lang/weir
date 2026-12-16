// corpus.md §5.S.2 R-frozen-held-mut-elem-box-lent-after-rewrite ❌ R-Loan: R-frozen-held-mut-elem-box-rewritten-then-lent with no write after the lend: the array lent after its whole write, then read through `v`
// Unchecked, no element stamp is recorded yet when `*(*v).m` reads `a[1]`, so it reads as the array's latest write before it was lent, `*mm = [7, 8]`, after `v` was taken (`slot_stamp`): frozen-referent. Read as 0, the run would end `value 8`.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct H: forget { m: &mut Int }
fn main[al: Alloc]() -> Int {
    let b = new[al] ([1, 2]);
    let m0 = array_mut(&mut *b, 0usize);
    let mm = &mut *b;
    let h = H { m: array_mut(&mut *b, 1usize) };
    let v = &h;
    *mm = [7, 8];
    let e = array_ref(&*b, 0usize);
    let x = *(*v).m;
    destroy b;
    x
}
