// corpus.md §5.V R-binder-local-like-variant ❌ W-Name A local spelled like a nullary variant: a placed operand (`alloc_ref`, a placed literal's field) read the variant in the checker and the local at run time (decision 271; ill-formed run)
//~ ERROR W-Name @7
//~ UNCHECKED ill-formed
enum Opt: forget copy { Full(Int), Empty }
fn main[al: Alloc]() -> Int {
    let p = arena[al]();
    let Empty = 5;
    let r = alloc_ref(p, Empty);
    match *r {
        Full(v) => v,
        Empty => 0,
    }
}
