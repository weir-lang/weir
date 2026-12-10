// corpus.md §5.S.6 A-rc-holder-mut-field-beside ✅ value 6: a write through the `&mut` field `x.m` beside `s = &*x.h` writes no holder: the holder loan of `x` at path `h` freezes nothing, so it is not ended as a shared loan of storage holding that `&mut` would be (decision 7821)
// The prototype (decision 7790) rejected it: `freezes` read the holder loan as a shared borrow of all `x` reaches. Rust accepts it: `&*x.h` borrows the field `h`, and `*x.m = 5` writes through the field `m`.
//~ OUTCOME value 6
struct S: destruct { h: Rc[heap] Int, m: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let x = S { h: rc[al](1), m: &mut n };
    let s = &*x.h;
    *x.m = 5;
    let v = *s;
    destroy[al] x;
    v +% n
}
