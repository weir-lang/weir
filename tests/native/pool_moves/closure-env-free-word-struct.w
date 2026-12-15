// A closure made in a callee handed an arena's box (so its environment holds a `Free` word) before a pool moves into an owned struct: the closure reads the pool after the field grows.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
struct P: forget { x: Int }
fn k<T: forget>[al: Alloc, pn: Panic](x: T) -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let f = || -> Int { gen_get[pn](g).v };
    let s = S { q: p };
    for i in 0..100 { let h = gen_new(s.q, N { v: i }); };
    let r = f();
    destroy s;
    forget x;
    r
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { x: 2 } };
    let r = k<Box[a] P>[al, pn](b);
    destroy a;
    r
}
