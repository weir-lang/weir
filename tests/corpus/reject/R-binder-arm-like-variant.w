// corpus.md §5.K.22 R-binder-arm-like-variant ❌ W-Name As R-binder-closure-param-like-variant with a `match` arm's binder (decision 271; ill-formed run)
//~ ERROR W-Name @8
//~ UNCHECKED ill-formed
enum Opt: forget copy { Full(Int), Empty }
fn main[al: Alloc]() -> Int {
    let p = arena[al]();
    match Full(5) {
        Full(Empty) => {
            let r = alloc_ref(p, Empty);
            match *r { Full(v) => v, Empty => 0 }
        },
        Empty => 0,
    }
}
