// corpus.md §5.K.168 A-glue-body-home-box-arena ✅ A-glue-body-home-box-free in an arena: the glue's `f: Free[home]` is the arena owner's `free`, and the body's reclaim of the box performs no op
// Decision 2821. Where nothing serves the arena's region, a `Free` of a region an owner holds is the owner's (R-DropRow clause 15).
//~ OUTCOME value 0
struct P: forget { x: Int }
struct G: destruct { b: Box[home] P } drop[f: Free[home]] { let b = self.b; destroy b }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let g: G[a] = G { b: new[a.alloc] P { x: 1 } };
        destroy g;
    };
    0
}
