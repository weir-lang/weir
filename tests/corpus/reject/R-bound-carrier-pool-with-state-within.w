// corpus.md §5.J R-bound-carrier-pool-with-state-within ❌ R-BoundSupply: a handler whose state holds a pool storing an arena over a user backing whose clauses call a row-less extern is installed inside a `within` block, and its `finally` destroys the pool (decisions 7151, 7153)
// The `with` records what its state carries by identity, here `bk` through the pool's node, and its `finally` runs it inside the block, held by its closed clause row `{foreign}` (R-BoundSupply clauses 2, 7). Rewritten over an owner from the budget case of the same name. Unchecked, `effect-row` fires inside the block at the backing's extern call.
//~ ERROR R-BoundSupply @17
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect K { tail op go() -> Unit; }
handler KH(p: Pool[Arena]) for K { tail go() { () } finally { let x = self.p; destroy x } }
limit soft = names only {Alloc, Free, K} ground {heap, block, halt};
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let y = alloc_ref(a, Q { x: 1 });
        let p = pool[al]();
        let g = gen_new(p, a);
        within soft { with k = KH(p) { k.go() } };
        1
    }
}
