// corpus.md §5.S.2 R-frozen-held-mut-elem-box-rewritten ❌ R-Loan: `v = &h`, `h` holding an element `&mut` into a boxed array, is read through after another element and then the array whole were written
// `v` freezes what `h.m` reaches (R-Loan, decision 644), and the later `&mut *b` borrows end the earlier ones. Unchecked, the array is lent to no shared borrow below it, so its element writes record no element stamps and an element reads as the array's latest write (`stamp_write`, `slot_stamp`); `*mm = [7, 8]` rewrote `a[1]` after `v` was taken: frozen-referent. Had the write of `a[0]` started element stamps without `a[1]`'s, the whole write, which stamps only the array, would leave `a[1]` reading as unwritten and the run would end `value 8`.
//~ ERROR R-Loan @13
//~ ERROR R-Loan @14
//~ UNCHECKED violation frozen-referent
struct H: forget { m: &mut Int }
fn main[al: Alloc]() -> Int {
    let b = new[al] ([1, 2]);
    let m0 = array_mut(&mut *b, 0usize);
    let mm = &mut *b;
    let h = H { m: array_mut(&mut *b, 1usize) };
    let v = &h;
    *m0 = 5;
    *mm = [7, 8];
    let x = *(*v).m;
    destroy b;
    x
}
