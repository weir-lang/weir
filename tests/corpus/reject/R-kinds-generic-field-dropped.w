// corpus.md §5.V R-kinds-generic-field-dropped ❌ R-Linear: `O<T: linear>: destruct { o: Option<T> }` is `destruct` at the declaration, and `O<Tok>` is linear by its argument (R-Kinds clause 5): dropping one drops its `Tok`, in `main` and in a function generic in `T` (decision 13090)
// A-kinds-generic-field-joins's neighbour: the instance is judged, not the declaration.
//~ ERROR R-Linear @8
//~ ERROR R-Linear @11
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
struct O<T: linear>: destruct { o: Option<T> }
fn lose<T: linear>(o: O<T>) -> Unit {
    ()
}
fn main() -> Unit { let o = O<Tok> { o: Some<Tok>(Tok { n: 1 }) }; lose<Tok>(O<Tok> { o: None<Tok>() }); () }
