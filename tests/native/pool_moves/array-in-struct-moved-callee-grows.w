// A struct holding an array whose element holds its home's pool, moved by a `let`, then grown by a callee given `&mut`.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
struct A2: destruct { a: Array[1] S[home] }
fn growa(o: &mut A2[_]) -> Unit { let r = array_mut(&mut o.a, 0usize); for i in 0..100 { let h = gen_new(r.q, N { v: i }); } }
fn main[al: Alloc, pn: Panic]() -> Int {
    let o = A2 { a: [S { q: pool[al]() }] };
    let r = array_ref(&o.a, 0usize);
    let g = gen_new(r.q, N { v: 1 });
    let o2 = o;
    growa(&mut o2);
    let x = gen_get[pn](g).v;
    destroy o2;
    x
}
