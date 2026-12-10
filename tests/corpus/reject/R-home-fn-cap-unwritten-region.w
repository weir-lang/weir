// corpus.md §5.K.6 R-home-fn-cap-unwritten-region ❌ R-Home: a `fn`/`dyn fn` parameter type `fn[x: Alloc]() -> …` whose capability names no region, called with a closure the caller wrote and supplied `c` over an arena
// Decision 2944 (hole). A capability with no written region in a parameter's `fn`/`dyn` type serves the `_` of the code that wrote the type, but a call never paired the callee's `_` with the argument's, so a closure written in the caller allocated in the arena `c` fixes the callee's `_` to. Now the argument's `_` is held to the region `c` fixes. Shapes: in `main`, a `fn` parameter returning the `heap` box and a `dyn fn` parameter; in a non-`main` function, a closure assigning the box into a captured local. The base checker accepted every shape. Unchecked, `destroy a` releases the arena with the box live (region-liveness monitor).
//~ ERROR R-Home @14
//~ ERROR R-Home @21
//~ ERROR R-Home @27
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
fn user[c: Alloc](f: fn[x: Alloc]() -> Box[heap] P) -> Box[heap] P { f[c]() }
fn user_dyn[c: Alloc](d: &Box[heap] dyn fn[x: Alloc]() -> Box[heap] P) -> Box[heap] P { d[c]() }
fn user_int[c: Alloc](f: fn[x: Alloc]() -> Int) -> Int { f[c]() }
fn captured[al: Alloc]() -> Int {
    let keep = None<Box[_] P>;
    let a = arena[al]();
    let n = with a { user_int[a.alloc](fn[x: Alloc] || -> Int { let o = replace(&mut keep, Some<Box[_] P>(new[x] P { x: 5 })); match o { Some(b) => destroy[x] b, None => () }; 1 }) };
    destroy a;
    let v = match keep { Some(b) => { let v = b.x; destroy[al] b; v }, None => 0 };
    v +% n
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { user[a.alloc](fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } }) };
    destroy a;
    let n = b.x;
    destroy b;
    let d = dyn[al] fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } };
    let e = arena[al]();
    let c = with e { user_dyn[e.alloc](&d) };
    destroy e;
    let m = c.x;
    destroy c;
    destroy d;
    n +% m +% captured[al]()
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
