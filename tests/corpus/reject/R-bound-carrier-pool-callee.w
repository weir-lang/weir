// corpus.md §5.J R-bound-carrier-pool-callee ❌ R-BoundSupply: a pool storing an arena over a user backing whose clauses call a row-less extern is handed by value to a function within `soft`, which destroys it (decision 7151)
// The argument carries the backing `bk` of the arena its node stores, which the callee's release of the pool runs: the call holds its closed clause row `{foreign}` to `soft` (R-BoundSupply clauses 2, 7). Rewritten over an owner from the budget case of the same name. Unchecked, `effect-row` fires inside `rt` at the backing's extern call.
//~ ERROR R-BoundSupply @16
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn rt(p: Pool[Arena]) -> Unit within soft { destroy p }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let y = alloc_ref(a, Q { x: 1 });
        let p = pool[al]();
        let g = gen_new(p, a);
        rt(p);
        1
    }
}
