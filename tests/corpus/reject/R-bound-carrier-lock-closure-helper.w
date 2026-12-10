// corpus.md §5.J R-bound-carrier-lock-closure-helper ❌ R-BoundSupply: inside `within soft`, a `with_lock` closure literal hands its parameter, an in-view `Arena` payload, to a helper that allocates through it; the arena's backing calls a row-less extern (decision 7258)
// Rewritten over an owner from the budget case of this name, which was R-Residual. The closure sees the payload only as its parameter, which depends on what the payload carries (`RunParams::Lent`): the helper's call enters the backing `bk`, run in the block charging nothing for it and held by its atom and clause row `{foreign}` (R-BoundSupply clauses 2, 7). Unchecked, `effect-row` fires inside the block.
//~ ERROR R-BoundSupply @13
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn rh(y: &mut Arena) -> Unit { let q = alloc_ref(*y, Q { x: 1 }); () }
fn main[lk: Lock, al: Alloc]() -> Int {
    with bk = Bk[al] {
        let m = mutex<Arena>(arena[bk]());
        within soft { lk.with_lock(&m, |x: &mut Arena| -> Unit { rh(x) }) };
        destroy m;
        1
    }
}
