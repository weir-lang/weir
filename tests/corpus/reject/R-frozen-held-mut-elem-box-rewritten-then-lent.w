// corpus.md §5.S.2 R-frozen-held-mut-elem-box-rewritten-then-lent ❌ R-Loan: R-frozen-held-mut-elem-box-rewritten's neighbour, the array lent to a shared element borrow after its whole write, then `a[0]` written again
// Unchecked, `array_ref(&*b, 0usize)` lends the array after `*mm = [7, 8]`, at that write (`Obj::lent`); the write of `a[0]` then starts element stamps, each unwritten element's at that floor (`stamp_write`), so `a[1]` reads as written after `v` was taken: frozen-referent. With the floor taken as 0 the read would end `value 8`.
//~ ERROR R-Loan @13
//~ ERROR R-Loan @15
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
    *m0 = 5;
    let x = *(*v).m;
    destroy b;
    x
}
