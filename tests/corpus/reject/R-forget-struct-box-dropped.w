// corpus.md §5.O.3 R-forget-struct-box-dropped ❌ W-ExplicitDrop

// `W: forget` may hold a `Box` (R-Kinds: `destr(Box[r] P) = destr(P)`), so `W` is not `needs_drop`, but it must still be destroyed: `Index::must_destroy` holds for a value that owns a box by value, itself or through its fields, transitively, and every site gated by it (`end_scope`, `merge`, `edge_check`, handler state, assignment, projection from temporaries) follows. `R-NeedsDrop` and `R-Kinds` are unchanged, and `forget w` stays legal: it leaks the box (A-forget-struct-box-forget). Unchecked, `w` dies by implicit drop, which leaves the box owned, and releasing `a` finds it (§8.1). Region-liveness monitor.
//~ ERROR W-ExplicitDrop @10
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct W: forget { b: Box[home] P }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let w: W[a] = with a { W { b: new[a.alloc] P { x: 1 } } };
    1
}
//| struct P: forget { x: Int }
//| struct W: forget { b: Box[home] P }
//| fn main() -> Int {
//|     let a = arena();
//|     let w: W[a] = with a { W { b: new[a.alloc] P { x: 1 } } };
//|     1
//| }
