// An array whose element holds its home's pool, passed by value through a callee that returns it, then grown by a callee given `&mut`: the region's pool is the returned array's element.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
fn pa(a: Array[1] S[_]) -> Array[1] S[_] { a }
fn growa(a: &mut Array[1] S[_]) -> Unit { let r = array_mut(a, 0usize); for i in 0..100 { let h = gen_new(r.q, N { v: i }); } }
fn main[al: Alloc, pn: Panic]() -> Int {
    let a = [S { q: pool[al]() }];
    let r = array_ref(&a, 0usize);
    let g = gen_new(r.q, N { v: 1 });
    let a2 = pa(a);
    growa(&mut a2);
    let x = gen_get[pn](g).v;
    destroy a2;
    x
}
