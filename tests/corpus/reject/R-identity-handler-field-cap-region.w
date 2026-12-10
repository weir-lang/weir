// corpus.md §5.D.1 R-identity-handler-field-cap-region ❌ R-Home: a handler field `b: Box[_] P`, its `_` fixed by the arena capability `al`, given a heap box
// Decision 12874 (a mutant of the review's diff survived without it). Unchecked, `region-identity` fires at the installation: the field's box lies in `heap` where `_` names the arena. The installation is checked although the handled effect names no region (decision 12872's `install`).
//~ ERROR R-Home @10
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
effect E { tail op e() -> Int; }
handler H[al: Alloc](b: Box[_] P) for E { tail e() { let t = new[al] P { x: 0 }; forget t; self.b.x } finally { let b = self.b; forget b } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = with a { with h = H[a.alloc](new[al] P { x: 3 }) { h.e() } };
    destroy a;
    n
}
