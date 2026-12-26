// corpus.md §5.K.207 R-home-box-before-the-owner-field ❌ R-Home: a new arena given for the owner field `t` opens the region of the instance, and the box given before it for a field in that region is in `heap`
// Found among generated programs, beside the self-hosted check, which accepted it. With the two fields the other way round it was told.
//~ ERROR R-Home @11
//~ UNCHECKED violation ambient
struct N: forget { x: Int }
effect Rd { tail op rd() -> Int; }
handler R(b: Box[_] N, t: Tracked) for Rd {
    tail rd() { (*self.b).x }
    finally { let b = self.b; let t = self.t; destroy b; destroy t }
}
fn main[al: Alloc]() -> Int { with c = R(new[al] N { x: 1 }, tracked_arena[al]()) { c.rd() } }
