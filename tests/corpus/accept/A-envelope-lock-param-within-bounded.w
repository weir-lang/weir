// corpus.md §5.J A-envelope-lock-param-within-bounded ✅ R-BoundSupply: R-envelope-lock-param-within-handed's neighbour: `crit` runs within `soft`, so its callers hold the handed pool's backing, which runs nothing but the root's (decision 7257)
// Rewritten over an owner from the budget case of this name. The stand-in the handed payload brings to `f`'s envelope is admitted where `crit` is itself within `soft` (R-BoundSupply clause 4); `main`'s call of `crit` hands it the pool, whose backing's clause row is within `soft`.
//~ OUTCOME value 1
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn crit[lk: Lock](m: &Mutex[Pool], f: fn(&mut Pool) -> Unit within soft) -> Unit within soft { within soft { lk.with_lock(m, f) } }
fn main[lk: Lock, al: Alloc]() -> Int {
    with bk = Bk[al] {
        let m = mutex(pool[bk]());
        crit[lk](&m, |q: &mut Pool| -> Unit { let g = gen_new(*q, Q { x: 1 }); () });
        destroy m;
        1
    }
}
