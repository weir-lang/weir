// corpus.md §5.J R-bound-carrier-pool-perform-within ❌ R-BoundSupply: a `within` block performs an op handing a pool that stores a pool over a user backing to a clause destroying it; the backing's `free` performs an `Lg` whose clause calls a row-less extern (decision 7151)
// Rewritten over an owner from the budget case of this name, whose pool stored a `Budget{Lg}` and was R-Residual: the op argument carries the stored pool's backing `h`, which the clause's release of the outer pool runs charging nothing, so the block holds it by its atom and clause row, `{foreign}`, which `soft` excludes (R-BoundSupply clause 7, R-Residual clause 6). A budget's reclaimer was charged its `E`, so its row was R-Residual's; a backing's is R-BoundSupply's. Unchecked, `effect-row` fires inside the block at the extern call.
//~ ERROR R-BoundSupply @21
//~ UNCHECKED violation effect-row
effect Lg { tail op lg(n: Int) -> Unit; }
extern "C" fn poke(a: Int) -> Int { a }
handler LgF for Lg shared { tail lg(n: Int) { poke(n); () } }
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
