// corpus.md §5.D.1 R-rpoly-closure-binder-cap-fixes-region ❌ R-Home
// `f`'s binder `a` shadows the owner `a`, so its parameter `q: Resp[a]` is in the binder's region, which the capability `b.alloc` fixes to `b`: `y`, in the owner `a`'s region, does not fit. Before decision 240 the parameter type meant the owner `a` while `[c: Alloc[a]]` meant the binder, and the call checked.
//~ ERROR R-Home @11
struct P: forget { x: Int }
struct Resp: forget { b: Box[home] P }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let f = for<a: region>[c: Alloc[a]] |q: Resp[a]| -> Int { let v = q.b.x; forget q; v };
    let b = arena[al]();
    let y = with a { Resp { b: new[a.alloc] P { x: 3 } } };
    with b { f[b.alloc](y) }
}
//~ UNCHECKED violation region-identity
