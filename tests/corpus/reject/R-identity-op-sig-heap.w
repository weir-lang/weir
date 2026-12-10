// corpus.md §5.D.1 R-identity-op-sig-heap ❌ W-Type: an op signature `mk(n: Int) -> Box[heap] P` answered with a box the handler allocates through an arena's `Alloc`
// Decision 12874 (a mutant of the review's diff survived without it). Unchecked, `region-identity` fires at `mk`'s result: `heap` written in the op signature names the root heap, and the box lies in the arena.
//~ ERROR W-Type @7
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
effect Mk { tail op mk(n: Int) -> Box[heap] P; }
handler H[al: Alloc] for Mk { tail mk(n: Int) { new[al] P { x: n } } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = with a { with h = H[a.alloc] { let b = h.mk(1); let n = b.x; forget b; n } };
    destroy a;
    n
}
