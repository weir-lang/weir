// corpus.md §5.J R-bound-carrier-pool-within ❌ R-BoundSupply: a `within` block within `names only {Alloc, Free} ground {heap, block, halt}` destroys a pool whose node stores an arena over a user backing whose clauses call a row-less extern (decision 7151)
// A pool's release runs the glue of every value its nodes hold, here the stored arena's release, which runs its backing `bk`'s `free`: the block is entered with `bk` as a carrier the use runs, held by its closed clause row `{foreign}` (R-BoundSupply clauses 2, 7). Before decision 7151 the type walk skipped a pool's release list. Rewritten over an owner from the budget case of the same name. Unchecked, `effect-row` fires inside the block at the backing's extern call.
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
        let p = pool[al]();
        let g = gen_new(p, a);
        within soft { destroy p };
        1
    }
}
//| within soft { destroy p }
