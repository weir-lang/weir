// corpus.md §5.K.6 A-clause-owner-param-used ✅ A `tail` clause allocates in its own owner parameter's region and returns an `Int` read from it (decision 261); a `raise` clause runs after the body that may hold the owner's backing is unwound (R-clause-raise-owner-param)
//~ OUTCOME value 3

struct P: forget { x: Int }
effect Boom { tail op boom(a: Arena) -> Int; }
handler H for Boom { tail boom(a: Arena) { let r = alloc_ref(a, P { x: 3 }); r.x } }
fn main[al: Alloc]() -> Int {
    with b = H { b.boom(arena[al]()) }
}
