// corpus.md §5.K.6 A-home-op-fn-cap-unwritten-same-region ✅ R-home-op-fn-cap-unwritten-region's neighbour: the handler instances are installed over `al`, so their `_` is the performer's `heap`
// Decision 3041. The op parameter's `_` is the instance's, here `heap` through `HM[al]` and `HD[al]`, the same region the closures allocate in, so no box lands in the arena that `destroy a` releases.
//~ EVERY value 11
struct P: forget { x: Int }
handler Fw[up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
effect Mk { tail op run(f: fn[x: Alloc]() -> Int) -> Int; }
handler HM[a: Alloc] for Mk { tail run(f: fn[x: Alloc]() -> Int) { with y = Fw[a] { f[y]() } } }
effect Mkd { tail op run(d: &Box[heap] dyn fn[x: Alloc]() -> Box[heap] P) -> Box[heap] P; }
handler HD[a: Alloc] for Mkd { tail run(d: &Box[heap] dyn fn[x: Alloc]() -> Box[heap] P) { d[a]() } }
fn user[m: Mk](f: fn[x: Alloc]() -> Int) -> Int { m.run(f) }
fn main[al: Alloc]() -> Int {
    let keep = None<Box[_] P>;
    let a = arena[al]();
    let n = with a { with m = HM[al] { user[m](fn[x: Alloc] || -> Int { let o = replace(&mut keep, Some<Box[_] P>(new[x] P { x: 5 })); match o { Some(b) => destroy[x] b, None => () }; 1 }) } };
    destroy a;
    let v = match keep { Some(b) => { let v = b.x; destroy[al] b; v }, None => 0 };
    let d = dyn[al] fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } };
    let a2 = arena[al]();
    let b = with a2 { with m = HD[al] { m.run(&d) } };
    destroy a2;
    let w = b.x;
    destroy b;
    destroy d;
    v +% n +% w
}
