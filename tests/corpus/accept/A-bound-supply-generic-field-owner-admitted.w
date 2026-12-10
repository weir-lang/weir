// corpus.md §5.J A-bound-supply-generic-field-owner-admitted ✅ R-BoundSupply: R-bound-supply-generic-field-owner with a limit admitting the backing, the root `Alloc`, and its row (decision 11387; value 1)
// The caller holds what the argument carries by its atom and clause row, which `wide` admits.
//~ OUTCOME value 1
limit wide = names only {Alloc} ground {heap, block, halt};
struct Wr<T>: destruct { a: &Arena, t: T }
fn rt<T>(x: Wr<T>) -> Unit within wide { match x { Wr(b, e) => { destroy e } } }
fn main[al: Alloc]() -> Int { let a0 = arena[al](); let a = arena[al](); with a { let y = alloc_ref(a, 1); () }; rt<Arena>(Wr<Arena> { a: &a0, t: a }); destroy a0; 1 }
