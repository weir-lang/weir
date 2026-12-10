// corpus.md §5.J A-bound-carrier-lock-closure-helper-quiet ✅ R-BoundSupply: a `within` block runs `with_lock` on an in-view `Mutex[Arena]` with a closure handing its parameter to a helper that allocates through it; the arena's backing runs nothing of its own (decision 7258)
// The helper's call enters the payload's backing `bk` through the closure's parameter; its closed clause row, the root `Alloc`'s, is within `soft`. With a backing calling a row-less extern the block is refused. Rewritten over an owner from the budget case of the same name.
//~ OUTCOME value 1
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn rh(q: &mut Arena) -> Unit { let y = alloc_ref(*q, Q { x: 1 }); () }
fn main[al: Alloc, lk: Lock]() -> Int {
    with bk = Bk[al] {
        let m = mutex<Arena>(arena[bk]());
        within soft { lk.with_lock(&m, |x: &mut Arena| -> Unit { rh(x) }) };
        destroy m;
        1
    }
}
