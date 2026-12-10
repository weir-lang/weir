// corpus.md §5.J A-bound-carrier-pool-outside ✅ R-BoundSupply: R-bound-carrier-pool-within's neighbour: the pool storing the arena is destroyed after the `within` block, outside it (decision 7151)
// The block runs nothing the pool carries: its release, and the stored arena's backing's extern call with it, runs in `main`, which no limit restricts. Rewritten over an owner from the budget case of the same name.
//~ OUTCOME value 1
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
        let k = within soft { 1 };
        destroy p;
        k
    }
}
