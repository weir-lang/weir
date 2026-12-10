// corpus.md §5.K.6 A-home-dyn-unwritten-region-field-result ✅ R-home-dyn-unwritten-region-field-result's neighbour: the `with` field's instance is over `al`, the result is read in the safe direction, and the struct field writes `Alloc[heap]`
// Decision 3041. The handler field's `_` is `heap` like the closure's; `mk`'s result type has its `_` in the arena's place, so its call supplies the arena's `alloc` (decision 12706: the `al` it once supplied is R-Home, R-home-dyn-call-result-cap-region); the struct field writes `x: Alloc[heap]` and `field` supplies `heap`, which the base checker wrongly rejected as W-Type at the struct literal. No box but a forgotten one is in an arena when it is released.
//~ EVERY value 15
struct P: forget { x: Int }
effect Mk { tail op run() -> Box[heap] P; }
handler HM[a: Alloc](d: Box[heap] dyn fn[x: Alloc]() -> Box[heap] P) for Mk {
    tail run() { let d = &self.d; d[a]() }
    finally { let d = self.d; forget d }
}
struct S: destruct { d: Box[heap] dyn fn[x: Alloc[heap]]() -> Box[heap] P } drop[f: Free[heap]] { let d = self.d; destroy[f] d }
fn mk[h: Alloc, g: Alloc[heap]]() -> Box[heap] dyn fn[x: Alloc]() -> Box[_] P { let t = new[h] P { x: 0 }; destroy[h] t; dyn[g] fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } } }
fn field[c: Alloc[heap]](s: &S) -> Box[heap] P { let d = &s.d; d[c]() }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { with m = HM[al](dyn[al] fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } }) { m.run() } };
    destroy a;
    let n = b.x;
    destroy b;
    let a2 = arena[al]();
    let d = with a2 { mk[a2.alloc, al]() };
    let b2 = with a2 { d[a2.alloc]() };
    let n2 = b2.x;
    forget b2;
    destroy d;
    destroy a2;
    let s = S { d: dyn[al] fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } } };
    let b3 = field[al](&s);
    let n3 = b3.x;
    destroy b3;
    destroy[al] s;
    n +% n2 +% n3
}
