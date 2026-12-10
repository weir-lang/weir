// corpus.md §5.J A-bound-carrier-pool-with-state-outside ✅ R-BoundSupply: R-bound-carrier-pool-with-state-within's neighbour: the same `with` is installed outside the `within` block, which only performs its op (decisions 7151, 7153)
// The `finally` destroying the pool runs at the `with`'s end, outside the block; the block runs `go`'s clause, which does nothing. Rewritten over an owner from the budget case of the same name.
//~ OUTCOME value 1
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
        with k = KH(p) { within soft { k.go() } };
        1
    }
}
