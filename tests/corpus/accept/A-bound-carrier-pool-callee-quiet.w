// corpus.md §5.J A-bound-carrier-pool-callee-quiet ✅ R-BoundSupply: R-bound-carrier-pool-callee's neighbour: the stored arena's backing runs nothing of its own, so the limited callee handed the pool holds its clause row, within `soft` (decision 7151)
// The argument carries `bk`, whose closed clause row is the root `Alloc`'s: within `soft` (R-BoundSupply clause 7). Rewritten over an owner from the budget case of the same name.
//~ OUTCOME value 1
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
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
