// corpus.md §5.K.6 R-home-dyn-unwritten-region-field-result ❌ W-Type, R-Home, W-Name: a `dyn fn[x: Alloc]` with no written region in a `with` constructor's field, a call result and a struct field is read with `x` serving another unit's `_`
// Decision 3041 (hole, found by review during the R-Envelope simplification attempt, decision 3040). A `dyn` built in `main` with `x` serving `heap` is called through a handler field (`HM[a.alloc](…)`), a result of `mk` (read in `result` as its own `_`) and a struct field (read in `field`), each with an arena capability, so the box lands in the arena. The unwritten region was no region, so none of these instantiations paired it; the base checker accepted all three. Now the `with` field is R-Home at the constructor argument (the instance's `_` is fixed to `a` by `a.alloc`, decision 3020), the result R-Home at `d[c]()`, and a struct field's unwritten capability region W-Name (fields name only `home` or `heap`), with the W-Type it causes at the literal. Unchecked, `destroy a` releases the arena with the box live (region-liveness monitor).
//~ ERROR W-Name @14
//~ ERROR R-Home @18
//~ ERROR R-Home @25
//~ ERROR W-Type @34
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
effect Mk { tail op run() -> Box[heap] P; }
handler HM[a: Alloc](d: Box[heap] dyn fn[x: Alloc]() -> Box[heap] P) for Mk {
    tail run() { let d = &self.d; d[a]() }
    finally { let d = self.d; forget d }
}
struct S: destruct { d: Box[heap] dyn fn[x: Alloc]() -> Box[heap] P } drop[f: Free[heap]] { let d = self.d; destroy[f] d }
fn mk[h: Alloc]() -> Box[_] dyn fn[x: Alloc]() -> Box[_] P { dyn[h] fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } } }
fn result[c: Alloc, h: Alloc[heap]]() -> Box[heap] P {
    let d = mk[h]();
    let b = d[c]();
    destroy[h] d;
    b
}
fn field[c: Alloc](s: &S) -> Box[heap] P { let d = &s.d; d[c]() }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { with m = HM[a.alloc](dyn[al] fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } }) { m.run() } };
    destroy a;
    let n = b.x;
    destroy b;
    let a2 = arena[al]();
    let b2 = with a2 { result[a2.alloc, al]() };
    destroy a2;
    let n2 = b2.x;
    destroy b2;
    let s = S { d: dyn[al] fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } } };
    let a3 = arena[al]();
    let b3 = with a3 { field[a3.alloc](&s) };
    destroy a3;
    let n3 = b3.x;
    destroy b3;
    destroy[al] s;
    n +% n2 +% n3
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
