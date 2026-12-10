// corpus.md §5.J R-bound-carrier-lock-param-borrowed ❌ R-BoundSupply: a `within` block calls `with_lock` with a callback parameter on a mutex whose payload borrows an in-view arena; the arena's backing calls a row-less extern (decisions 7169, 7257)
// Rewritten over an owner from the budget case of this name, which reported R-BoundSupply and R-Residual on the line. A callback parameter's body is unknown, so `with_lock` enters what the payload carries as a call's argument does: the backing of the arena it borrows, which the block holds by its atom and clause row (R-BoundSupply clause 7), and the call is an entry of `f`'s envelope `soft`, handed the same (clause 1). Unchecked, `effect-row` fires inside the callback.
//~ ERROR R-BoundSupply @14
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn grow(m: &mut Arena) -> Unit { let q = alloc_ref(*m, Q { x: 1 }); () }
fn app[lk: Lock, al: Alloc](f: fn(&mut &mut Arena[_]) -> Unit within soft) -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let m = mutex<&mut Arena[a]>(&mut a);
        within soft { lk.with_lock(&m, f) };
        destroy m;
        1
    }
}
fn main[lk: Lock, al: Alloc]() -> Int { app[lk, al](|x: &mut &mut Arena[_]| -> Unit { grow(*x) }) }
