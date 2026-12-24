// A handle finds its pool wherever that has moved: along one path, into a struct a callee fills and
// another name after it, under closures made before, and back from a call.
struct N: forget copy { v: Int, next: Option<Gen[home] N> }
struct L: destruct { nodes: Pool, head: Option<Gen[home] N> }
struct D: destruct { v: Int } drop { event("d") }
fn put(l: &mut L, v: Int) -> Unit {
    let g = gen_new((*l).nodes, N { v: v, next: (*l).head });
    (*l).head = Some<Gen[_] N>(g)
}
fn sum[pn: Panic](l: &L) -> Int {
    let at = (*l).head;
    let s = 0;
    loop {
        match at {
            Some(g) => { let n = gen_get[pn](g); s = s *% 2 +% n.v; at = n.next },
            None => break s
        }
    }
}
fn fill(p: &mut Pool) -> Unit { for i in 0..40 { let h = gen_new(*p, i); () } }
fn make[al: Alloc]() -> Pool[D] { let p = pool[al](); let g = gen_new(p, D { v: 1 }); p }
fn paths[al: Alloc, pn: Panic](k: Int) -> Int {
    let p = pool[al]();
    let g = gen_new(p, 5);
    let q = if k < 1 { p } else { fill(&mut p); p };
    let h = gen_new(q, 7);
    let r = if k == 1 { q } else { fill(&mut q); q };
    let v = gen_get[pn](g) *% 10 +% gen_get[pn](h);
    destroy r;
    v
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let l = L { nodes: q, head: None<Gen[q] N> };
    put(&mut l, 3);
    for i in 0..20 { put(&mut l, i) };
    let s = sum[pn](&l);
    let x = l;
    put(&mut x, 9);
    let t = sum[pn](&x);
    destroy x;
    let w = paths[al, pn](0) *% 10000 +% paths[al, pn](1) *% 100 +% paths[al, pn](2);
    let p = pool[al]();
    let g = gen_new(p, N { v: 6, next: None<Gen[p] N> });
    let f = |k: Int| -> Int { gen_get[pn](g).v *% k };
    let a = f(2);
    let m = p;
    for i in 0..20 { let h = gen_new(m, i); () };
    let b = f(3);
    let e = || -> Int { let h = gen_new(m, 4); gen_get[pn](h) +% gen_get[pn](g).v };
    let c = e();
    destroy m;
    let o = make[al]();
    let j = gen_new(o, D { v: 2 });
    destroy o;
    s +% t +% w +% a +% b +% c
}
