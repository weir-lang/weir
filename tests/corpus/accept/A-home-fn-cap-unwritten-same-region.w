// corpus.md §5.K.6 A-home-fn-cap-unwritten-same-region ✅ R-home-fn-cap-unwritten-region's neighbour: the callee's `c` is supplied over `al`, the caller's region, not over the arena
// Decision 2944. The callee's `_` and the closure's are one region, the caller's, so the box neither depends on `a` nor is live at `destroy a` (value 5 +% 6).
//~ OUTCOME value 11
struct P: forget { x: Int }
fn user[c: Alloc](f: fn[x: Alloc]() -> Box[heap] P) -> Box[heap] P { f[c]() }
fn user_int[c: Alloc](f: fn[x: Alloc]() -> Int) -> Int { f[c]() }
fn captured[al: Alloc]() -> Int {
    let keep = None<Box[_] P>;
    let a = arena[al]();
    let n = with a { user_int[al](fn[x: Alloc] || -> Int { let o = replace(&mut keep, Some<Box[_] P>(new[x] P { x: 5 })); match o { Some(b) => destroy[x] b, None => () }; 1 }) };
    destroy a;
    let v = match keep { Some(b) => { let v = b.x; destroy[al] b; v }, None => 0 };
    v +% n
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = user[al](fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } });
    destroy a;
    let n = b.x;
    destroy b;
    n +% captured[al]()
}
