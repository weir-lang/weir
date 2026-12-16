// corpus.md §5.S.2 R-frozen-box-elem-reborrow-lends ❌ R-Loan: a shared reborrow `&*e` of an element `&mut` into a boxed array, or into an array field of a boxed struct, is read after another element was written through a second `&mut`
// Each `array_mut` ends the loan of the one before it (R-Loan). Unchecked, `&*e` is a shared borrow below the array, which lends it element by element (`note_lent_at`): for `b`, a place rooted at the box's array with an element step; for `c`, at the boxed `W` with the array's field step, then the element. The write of the other element then stamps only that element, and each read of the unwritten one ends quiet: `value 4`. Were the array not lent, its elements would read as its latest write and either read would be a frozen-referent hit on an element no one wrote.
//~ ERROR R-Loan @13
//~ ERROR R-Loan @19
//~ UNCHECKED outcome
struct W: forget { a: Array[2] Int }
fn main[al: Alloc]() -> Int {
    let b = new[al] ([1, 2]);
    let e = array_mut(&mut *b, 1usize);
    let e2 = &*e;
    let m = array_mut(&mut *b, 0usize);
    *m = 5;
    let x = *e2;
    let c = new[al] W { a: [1, 2] };
    let f = array_mut(&mut c.a, 1usize);
    let f2 = &*f;
    let n = array_mut(&mut c.a, 0usize);
    *n = 5;
    let y = *f2;
    destroy b;
    destroy c;
    x +% y
}
