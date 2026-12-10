// corpus.md §5.J R-bound-supply-generic-field-owner ❌ R-BoundSupply: an arena handed in the type-parameter field of a struct that also borrows an arena, to a callee within `names only {} ground {halt}` that destroys the field (decision 11387)
// `rt` sees the `&Arena` field and charges what it does with it, but sees `t` at `T` and charges nothing for destroying it (R-Owner clause 7); its summary says it enters the argument's backings, not through which field, so a parameter type naming a type parameter makes the caller hold them all whatever `quiet` names (R-BoundSupply clause 7). Accepted at 0604ababd.
//~ ERROR R-BoundSupply @8
//~ UNCHECKED violation effect-row
limit quiet = names only {} ground {halt};
struct Wr<T>: destruct { a: &Arena, t: T }
fn rt<T>(x: Wr<T>) -> Unit within quiet { match x { Wr(b, e) => { destroy e } } }
fn main[al: Alloc]() -> Int { let a0 = arena[al](); let a = arena[al](); with a { let y = alloc_ref(a, 1); () }; rt<Arena>(Wr<Arena> { a: &a0, t: a }); destroy a0; 1 }
