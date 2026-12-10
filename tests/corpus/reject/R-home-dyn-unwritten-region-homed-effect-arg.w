// corpus.md §5.K.6 R-home-dyn-unwritten-region-homed-effect-arg ❌ W-Type, W-Name: a `dyn fn[x: Alloc]` with no written region as a handled effect's type argument, and as a homed struct's field read through `&S[_]`, is called with an arena capability
// Decision 3041 (hole, found by review during the R-Envelope simplification attempt, decision 3040; witnesses from the R-Home region attempt). The `dyn` built in `main` has `x` serving `heap`, but `H`'s clause, where the effect's type argument `F` is that `dyn` type, and `call_it`, reading the field of an `S[_]`, call it with the arena's `Alloc`, so the box lands in the arena. The unwritten region was no region, so neither the effect's type argument nor the homed field type paired it, and the base checker accepted both. Now the perform is W-Type and the field type W-Name (fields name only `home` or `heap`), with the W-Type it causes at the struct literal. Unchecked, `destroy a` releases the arena with the box live (region-liveness monitor).
//~ ERROR W-Name @8
//~ ERROR W-Type @17
//~ ERROR W-Type @25
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
struct S: destruct { b: Box[home] P, d: Box[heap] dyn fn[x: Alloc]() -> Box[heap] P }
fn call_it[c: Alloc](s: &S[_]) -> Box[heap] P { let d = &s.d; d[c]() }
effect Run<F> { tail op run(f: &F) -> Box[heap] P; }
handler H[c: Alloc] for Run<Box[heap] dyn fn[x: Alloc]() -> Box[heap] P> {
    tail run(f: &Box[heap] dyn fn[x: Alloc]() -> Box[heap] P) { f[c]() }
}
fn main[al: Alloc]() -> Int {
    let d = dyn[al] fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } };
    let a = arena[al]();
    let b = with a { with m = H[a.alloc] { m.run(&d) } };
    destroy a;
    let n = b.x;
    destroy b;
    destroy d;
    let d2 = dyn[al] fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } };
    let a2 = arena[al]();
    let b0 = with a2 { new[a2.alloc] P { x: 1 } };
    let s = S { b: b0, d: d2 };
    let b2 = with a2 { call_it[a2.alloc](&s) };
    with a2 { destroy[a2.alloc, al] s };
    destroy a2;
    let n2 = b2.x;
    destroy b2;
    n +% n2
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
