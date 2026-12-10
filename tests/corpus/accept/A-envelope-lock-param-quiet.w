// corpus.md §5.J A-envelope-lock-param-quiet ✅ R-BoundSupply: R-envelope-lock-param-byvalue's neighbour: the arena's backing runs nothing but the root's, so `f`'s envelope admits its clause row (decision 7257)
// Rewritten over an owner from the budget case of this name. The lock's call of `f` enters its envelope `soft`, handed the payload's backing, whose clause row is within it.
//~ OUTCOME value 1
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn app[lk: Lock, al: Alloc](f: fn(&mut Arena) -> Unit within soft) -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let m = mutex<Arena>(a);
        lk.with_lock(&m, f);
        destroy m;
        1
    }
}
fn main[lk: Lock, al: Alloc]() -> Int { app[lk, al](|x: &mut Arena| -> Unit { let q = alloc_ref(*x, Q { x: 1 }); () }) }
