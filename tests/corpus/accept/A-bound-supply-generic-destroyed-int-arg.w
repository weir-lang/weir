// corpus.md §5.J A-bound-supply-generic-destroyed-int-arg ✅ R-BoundSupply: a callee within `names only {} ground {halt}` that destroys values of `T` is handed, beside them, an `&Wr<Int>` borrowing an arena that it never uses (decision 11387; value 1)
// An argument enters what destroying a type parameter's values runs only where that parameter's type argument may hold an owner (R-Owner clause 9): `Int` holds none, and `rt` names no use of `x`, so `quiet` holds no backing at the call.
//~ OUTCOME value 1
limit quiet = names only {} ground {halt};
struct Wr<T>: destruct { a: &Arena, t: T }
fn rt<T>(x: &Wr<T>, y: T) -> Unit within quiet { destroy y }
fn main[al: Alloc]() -> Int { let a0 = arena[al](); with a0 { let z = alloc_ref(a0, 1); () }; let w = Wr<Int> { a: &a0, t: 5 }; rt<Int>(&w, 3); destroy w; destroy a0; 1 }
