// corpus.md §5.T R-take-apart-arity ❌ W-Arity: the pattern taking a struct apart binds each of its fields, one binder per field
// `Entry` has two fields; the pattern binds one.
//~ ERROR W-Arity @8
//~ UNCHECKED ill-formed
struct Entry: forget { k: Int, v: Int }
fn main() -> Int {
    let e = Entry { k: 7, v: 1 };
    match e { Entry(k) => k }
}
