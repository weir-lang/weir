// corpus.md §5.K.203 R-project-temporary-box-of-box-forms ❌ W-ExplicitDrop clause 4: a call result, a nested projection and a user allocator's box of a box each drop both boxes of the temporary they project out of (hole, decision 6630)
// `mk[al]().x` projects out of a returned `Box[_] Box[_] G`, `(…).h.x` through both boxes and then a field, and the third reads through boxes a user allocator made: each drops two boxes undestroyed. Unchecked, the first projection's run ends at the explicit-drop monitor.
//~ ERROR W-ExplicitDrop @20
//~ ERROR W-ExplicitDrop @21
//~ ERROR W-ExplicitDrop @22
//~ UNCHECKED violation explicit-drop
struct H: forget { x: Int }
struct G: forget { x: Int, h: H }
struct D: destruct { x: Int } drop { event("drop") }
handler Count[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn mk[al: Alloc]() -> Box[_] Box[_] G {
    new[al] (new[al] G { x: 7, h: H { x: 8 } })
}
fn main[al: Alloc]() -> Int {
    with a = Count[al] {
        let p = mk[al]().x;
        let q = (new[al] (new[al] G { x: 1, h: H { x: 2 } })).h.x;
        let r = (new[a] (new[a] D { x: 7 })).x;
        p +% q +% r
    }
}
