// corpus.md §5.O.3 A-activate-owned-struct-taken-apart ✅ R-activate-owned-struct-shadow's neighbour: the owned struct is taken apart and its owner field's binder, an owner, is activated to free the box homed in it (value 3)
// Decision 6650: a `match` binder of the owner field is an owner local, branded with the struct's home, so `with o2 { … }` and `o2.free` name it.
//~ OUTCOME value 3
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P, o: Pool }
fn main[al: Alloc]() -> Int {
    let o = pool[al]();
    let b = with o { new[o.alloc] P { x: 3 } };
    let w = W { b: b, o: o };
    match w { W(b2, o2) => { let x = (*b2).x; with o2 { destroy[o2.free] b2 }; destroy o2; x } }
}
