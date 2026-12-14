// An array whose element holds its home's pool, moved into a struct's field, then grown by a callee given `&mut` to the field.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
struct A2: destruct { a: Array[1] S[home] }
fn growa(a: &mut Array[1] S[_]) -> Unit { let r = array_mut(a, 0usize); for i in 0..100 { let h = gen_new(r.q, N { v: i }); } }
fn main[al: Alloc, pn: Panic]() -> Int {
    let a = [S { q: pool[al]() }];
    let r = array_ref(&a, 0usize);
    let g = gen_new(r.q, N { v: 1 });
    let w = A2 { a: a };
    growa(&mut w.a);
    let x = gen_get[pn](g).v;
    destroy w;
    x
}
