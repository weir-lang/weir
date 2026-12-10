// corpus.md §5.K.22 R-binder-closure-param-like-variant ❌ W-Name A closure parameter spelled like a nullary variant: `alloc_ref`'s placed operand reads the variant in the checker and the parameter at run time (decision 271; ill-formed run)
//~ ERROR W-Name @7
//~ UNCHECKED ill-formed
enum Opt: forget copy { Full(Int), Empty }
fn main[al: Alloc]() -> Int {
    let p = arena[al]();
    let f = |Empty: Int| -> Int {
        let r = alloc_ref(p, Empty);
        match *r { Full(v) => v, Empty => 0 }
    };
    f(5)
}
