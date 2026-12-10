// corpus.md §5.J A-bound-carrier-pool-perform-within-quiet ✅ R-BoundSupply: R-bound-carrier-pool-perform-within's neighbour: the `Lg` handler the stored pool's backing performs runs nothing, so the block destroying the pool through the op stays within `soft` (decision 7151)
// Rewritten over an owner from the budget case of this name. The block holds the stored pool's backing by its atom and closed clause row, which `soft` admits.
//~ OUTCOME value 1
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
handler LgAlloc[up: Alloc, l: Lg] for Alloc region up { tail alloc(m: Layout) { up.alloc(m) } tail free(m: Mem[_]) { l.lg(1); up.free(m) } tail resize(m: &mut Mem[_], k: Layout) { up.resize(m, k) } }
struct N: forget { n: Int }
effect K { tail op kill(p: Pool[Pool[N]]) -> Unit; }
handler KH for K { tail kill(p: Pool[Pool[N]]) { destroy p } }
limit soft = names only {Alloc, Free, Lg, K} ground {heap, block, halt};
fn main[al: Alloc]() -> Int {
    with l = LgF {
        with h = LgAlloc[al, l] {
            with k = KH {
                let q = pool[h]();
                let x = gen_new(q, N { n: 1 });
                let p = pool[al]();
                let g = gen_new(p, q);
                within soft { k.kill(p) };
                1
            }
        }
    }
}
