// corpus.md §5.V R-binder-for-like-variant ❌ W-Name As R-binder-local-like-variant with a counted `for`'s binder, which the check did not read (decision 15984; ill-formed run). Native code read the variant wherever `Empty` is a bare value: a loop summing it gave 0, or IR of the wrong type.
//~ ERROR W-Name @7
//~ UNCHECKED ill-formed
enum Opt: forget copy { Full(Int), Empty }
fn main[al: Alloc]() -> Unit {
    let p = arena[al]();
    for Empty in 0..2 {
        let r = alloc_ref(p, Empty);
        match *r { Full(v) => (), Empty => () }
    }
}
