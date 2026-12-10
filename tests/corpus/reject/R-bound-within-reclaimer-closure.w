// corpus.md §5.J R-bound-within-reclaimer-closure ❌ R-BoundSupply, R-Residual: a closure called inside a `within` block performs on a handler instance made outside it, whose constructor captured a capability whose clause loops (decisions 6840, 6842)
// The closure's call runs its body inside the block, and with it `k`'s clause, which performs `l`: `k`, used from outside the block, is held there by its clause row, `l`'s `{diverge}` taken through `KH`'s constructor, which the limit excludes (R-BoundSupply clauses 3, 7). The perform through `k` may diverge, so the block's residual holds `diverge` too, reported at the closure (R-Residual). Unchecked, the run loops inside the block (fuel).
//~ ERROR R-Residual @14
//~ ERROR R-BoundSupply @15
//~ UNCHECKED inconclusive fuel
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { loop { } } }
effect K { tail op go() -> Unit; }
handler KH[l: Lg] for K { tail go() { l.lg(1) } }
limit soft = names only {Lg, K} ground {heap, block};
fn main() -> Int {
    with l = LgF {
        with k = KH[l] {
            let c = || -> Unit { k.go() };
            within soft { c() };
            destroy c;
            1
        }
    }
}
