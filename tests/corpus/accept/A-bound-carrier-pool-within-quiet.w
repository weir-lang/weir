// corpus.md §5.J A-bound-carrier-pool-within-quiet ✅ R-BoundSupply: R-bound-carrier-pool-within's neighbour: the stored arena's backing runs nothing of its own, so the block destroying the pool holds its clause row, within its limit (decision 7151)
// The backing the release runs inside the block is held by its closed clause row (R-BoundSupply clause 7), here the root `Alloc`'s, which `soft` admits. Rewritten over an owner from the budget case of the same name.
//~ OUTCOME value 1
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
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
