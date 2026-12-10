// corpus.md §5.J R-bound-carrier-envelope-arg ❌ R-BoundSupply: a callback typed `within soft` is called with an in-view arena over a user backing whose clauses call a row-less extern, which the closure bound to it allocates through and destroys (decision 7156)
// A callback called under `within soft` is an extent within `soft`: its value arguments' carriers are held there as at a limited callee's call, here the arena's backing `bk`, by its closed clause row `{foreign}` (R-BoundSupply clauses 1, 2, 7; R-Envelope clause 12). Rewritten over an owner from the budget case of the same name. Unchecked, `effect-row` fires at the backing's extern call inside the callback's call.
//~ ERROR R-BoundSupply @13
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let f: fn(Arena) -> Unit within soft = |x: Arena| -> Unit { let y = alloc_ref(x, Q { x: 1 }); destroy x };
        let a = arena[bk]();
        f(a);
        1
    }
}
