// corpus.md §5.K.6 R-home-dyn-call-result-cap-region ❌ R-Home: `mk`'s result `dyn fn[x: Alloc]() -> Box[_] P` is typed in the arena `a2` its call supplied, and is called with the arena `a3`'s `alloc`
// Decision 12706 (hole, found by the region-identity monitor's first run, decision 12702). A call of a `dyn` value instantiates only its own `for<…>` binders (R-Home clause 5), but the capability for `x: Alloc[a2]` was compared only when the type declared `heap`. Unchecked, region-identity fires at the closure's entry, before region-liveness would at `destroy a3` with the box live.
//~ ERROR R-Home @11
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
fn mk[g: Alloc]() -> Box[_] dyn fn[x: Alloc]() -> Box[_] P { dyn[g] fn[x: Alloc] || -> Box[_] P { new[x] P { x: 5 } } }
fn main[al: Alloc]() -> Int {
    let a2 = arena[al]();
    let a3 = arena[al]();
    let d = with a2 { mk[a2.alloc]() };
    let b2 = with a3 { d[a3.alloc]() };
    destroy a3;
    let n2 = b2.x;
    forget b2;
    forget d;
    destroy a2;
    n2
}
