// corpus.md §5.J R-envelope-lock-param-borrowed ❌ R-BoundSupply: `with_lock` calls a callback parameter typed `within soft` on an in-view `Mutex[&mut Arena[a]]` whose arena's backing calls a row-less extern (decisions 7249, 7257)
// Rewritten over an owner from the budget case of this name. As R-envelope-lock-param-byvalue, the payload a borrow of the arena: what it carries is the backing of the owner it borrows (R-BoundSupply clause 2), handed to `f`'s envelope at the lock's call of `f` (clause 1). Unchecked, `effect-row` fires inside the callback.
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
        lk.with_lock(&m, f);
        destroy m;
        1
    }
}
fn main[lk: Lock, al: Alloc]() -> Int { app[lk, al](|x: &mut &mut Arena[_]| -> Unit { grow(*x) }) }
