// corpus.md §5.O.3 R-activate-owned-struct-shadow ❌ W-Name As R-activate-owned-struct, the owned struct bound under its pool owner's name: the activation names the struct, which shadows the moved owner (ill-formed run)
// `let o = W { b: b, o: o }` binds `o` to a struct homed in the pool's region (R-Home clause 15), not to the pool, so `with o { … }` is W-Name as for any non-owner (decision 6650).
//~ ERROR W-Name @11
//~ UNCHECKED ill-formed
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P, o: Pool }
fn main[al: Alloc]() -> Int {
    let o = pool[al]();
    let b = with o { new[o.alloc] P { x: 1 } };
    let o = W { b: b, o: o };
    with o { () };
    destroy o;
    0
}
