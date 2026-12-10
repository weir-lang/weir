// corpus.md §5.J R-bound-carrier-tracked-within ❌ R-BoundSupply: a `within` block destroys a tracked arena whose cell stores an arena over a user backing whose clauses call a row-less extern (decision 7151)
// A tracked arena's release runs the glue of every cell it holds, here the stored arena's release running its backing `bk`'s `free`, held by its closed clause row `{foreign}` (R-BoundSupply clauses 2, 7). Before decision 7151 the type walk skipped a tracked arena's release list. Rewritten over an owner from the budget case of the same name. Unchecked, `effect-row` fires inside the block at the backing's extern call.
//~ ERROR R-BoundSupply @15
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let y = alloc_ref(a, Q { x: 1 });
        let t = tracked_arena[al]();
        let c = alloc_ref(t, a);
        within soft { destroy t };
        1
    }
}
