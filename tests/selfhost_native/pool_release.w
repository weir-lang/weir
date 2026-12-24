// What a release destroys: a pool's nodes, the last made first, a pool among them; what a `drop`
// block reads through a handle of another pool, which had moved; and what either of two owners
// stores, where one name is both.
struct P: forget { x: Int }
struct Q: forget copy { x: Int }
struct D: destruct { v: Int } drop {
    if self.v == 1 { event("d1") } else if self.v == 2 { event("d2") } else { event("d3") }
}
struct W: destruct { g: Gen[home] Q, b: Box[home] P } drop[pn: Panic] {
    if (*[pn] self.g).x == 9 { event("w9") } else { event("other") }
}
struct A: destruct { x: Int } drop { event("a") }
struct B: destruct { x: Int } drop { event("b") }
fn arenas[al: Alloc](c: Bool) -> Unit {
    let s: Tracked[A, B] = if c {
        let t = tracked_arena[al]();
        let x = alloc_ref(t, A { x: 1 });
        t
    } else {
        let t = tracked_arena[al]();
        let x = alloc_ref(t, B { x: 1 });
        t
    };
    destroy s
}
fn pools[al: Alloc](c: Bool) -> Unit {
    let s: Pool[A, B] = if c {
        let t = pool[al]();
        let x = gen_new(t, A { x: 1 });
        t
    } else {
        let t = pool[al]();
        let x = gen_new(t, B { x: 1 });
        t
    };
    destroy s
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let o = pool[al]();
    let n = gen_new(o, Q { x: 9 });
    let b = with o { new[o.alloc] P { x: 4 } };
    let w = W { g: n, b: b };
    let u = gen_new(o, Q { x: 8 });
    let q = o;
    destroy[pn] w;
    let p = pool[al]();
    let a = gen_new(p, D { v: 1 });
    let i = pool[al]();
    let j = gen_new(i, D { v: 2 });
    let r = pool[al]();
    let k = gen_new(r, i);
    let l = gen_new(p, D { v: 3 });
    destroy r;
    destroy p;
    let v = (*[pn] u).x;
    destroy q;
    arenas[al](true);
    arenas[al](false);
    pools[al](true);
    pools[al](false);
    v
}
