// corpus.md §5.D.1 R-identity-op-sig-ambient ❌ W-Type: an op signature `mk(b: Box[heap] P) -> Box[_] P` answered with the heap box it is handed, by a handler whose `_` its arena capability fixes
// Decision 12877 (a mutant of the review's diff survived without it; the review's probe L10, reshaped by decision 12886). Unchecked, `region-identity` fires at `mk`'s result: `_` in an op signature is the instance's `_` where the instance serves no region (R-Home clause 14), here the arena's, which `al` serves.
//~ ERROR W-Type @7
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
effect Mk { tail op mk(b: Box[heap] P) -> Box[_] P; }
handler H[al: Alloc] for Mk { tail mk(b: Box[heap] P) { let t = new[al] P { x: 0 }; forget t; b } }
fn main[al: Alloc]() -> Int { let a = arena[al](); let n = with a { with h = H[a.alloc] { let b = h.mk(new[al] P { x: 1 }); let n = b.x; forget b; n } }; destroy a; n }
