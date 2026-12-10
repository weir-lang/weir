// corpus.md §5.K.6 R-home-op-fn-cap-unwritten-region ❌ W-Type, R-Home: an op parameter `fn[x: Alloc]`/`dyn fn[x: Alloc]` with no written region serves the handler instance's `_`, fixed to an arena, while the performer's closure allocates in `heap`
// Decision 3041 (hole, found by review during the R-Envelope simplification attempt, decision 3040). An op parameter's unwritten capability region serves the instance's `_`, here the arena `a` fixed by `HM[a.alloc]`, but it was stored as no region, so the perform never paired it with the performer's closure, whose `x` serves `heap`; the clause supplies the arena and the closure leaves a `Box[heap]` in it. Shapes: a `dyn` argument (`main`), a closure literal (`literal`), and a callback parameter passed on to the op (`passed_on`); the base checker accepted each. The region is now filled with the writer's `_`, so the literal and `dyn` arguments are W-Type at the perform and the passed-on callback R-Home at `user`'s call. Unchecked, `destroy a` releases the arena with the box live (region-liveness monitor).
//~ ERROR W-Type @21
//~ ERROR R-Home @29
//~ ERROR W-Type @37
//~ UNCHECKED violation region-identity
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
fn literal[al: Alloc]() -> Int {
    let keep = None<Box[_] P>;
    let a = arena[al]();
    let n = with a { with m = HM[a.alloc] { m.run(fn[x: Alloc] || -> Int { let o = replace(&mut keep, Some<Box[_] P>(new[x] P { x: 5 })); match o { Some(b) => destroy[x] b, None => () }; 1 }) } };
    destroy a;
    let v = match keep { Some(b) => { let v = b.x; destroy[al] b; v }, None => 0 };
    v +% n
}
fn passed_on[al: Alloc]() -> Int {
    let keep = None<Box[_] P>;
    let a = arena[al]();
    let n = with a { with m = HM[a.alloc] { user[m](fn[x: Alloc] || -> Int { let o = replace(&mut keep, Some<Box[_] P>(new[x] P { x: 5 })); match o { Some(b) => destroy[x] b, None => () }; 1 }) } };
    destroy a;
    let v = match keep { Some(b) => { let v = b.x; destroy[al] b; v }, None => 0 };
    v +% n
}
fn main[al: Alloc]() -> Int {
    let d = dyn[al] fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } };
    let a = arena[al]();
    let b = with a { with m = HD[a.alloc] { m.run(&d) } };
    destroy a;
    let n = b.x;
    destroy b;
    destroy d;
    n +% literal[al]() +% passed_on[al]()
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
