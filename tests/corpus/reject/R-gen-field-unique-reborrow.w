// corpus.md §5.K.34 R-gen-field-unique-reborrow ❌ W-Type (R-GenCheck clause 6): a shared borrow of what a node reaches through an `&mut` or an `Rc` it holds is one of the node, since whoever takes the node's value writes or releases it
//~ ERROR W-Type @12
//~ ERROR W-Type @21
//~ ERROR W-Type @28
//~ ERROR W-Type @31
//~ UNCHECKED violation object-liveness
struct X: forget { m: &mut Int }
struct I: forget { x: X, k: Int }
struct P: forget { i: &mut I }
fn taken[al: Alloc, pn: Panic](n: &mut Int) -> Int {
    let p = pool[al](); let g = gen_new(p, X { m: n });
    let r = &*(*[pn] g).m;
    let x = gen_free[pn](p, g);
    *x.m = 5;
    let v = *r;
    destroy p;
    v
}
fn replaced[al: Alloc, pn: Panic](n: &mut Int, o: &mut Int) -> Int {
    let p = pool[al](); let g = gen_new(p, X { m: n });
    let r = &*(*[pn] g).m;
    let x = gen_set[pn](g, X { m: o });
    *x.m = 5;
    let v = *r;
    destroy p;
    v
}
fn deeper[pn: Panic](g: Gen[_] P) -> Int { let r = &*(*[pn] g).i.x.m; *r }
fn counted[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al](); let c = rc[al](1); let g = gen_new(p, c);
    let r = &**[pn] g;
    let x = gen_free[pn](p, g);
    destroy[al] x;
    let v = *r;
    destroy p;
    v
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let n = 1; let o = 2;
    taken[al, pn](&mut n) +% replaced[al, pn](&mut n, &mut o) +% counted[al, pn]()
}
