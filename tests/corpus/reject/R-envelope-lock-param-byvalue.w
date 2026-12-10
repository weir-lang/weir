// corpus.md §5.J R-envelope-lock-param-byvalue ❌ R-BoundSupply: `with_lock` calls a callback parameter typed `within soft` on an in-view `Mutex[Arena]` whose arena's backing calls a row-less extern (decisions 7249, 7257)
// Rewritten over an owner from the budget case of this name. `with_lock` is a call of `f` on the payload (R-Envelope clause 8), and a call of a callback typed `within soft` is an entry of its closure's extent, handed what its value arguments carry (R-BoundSupply clause 1): here the backing `bk`, clause row `{foreign}`. Unchecked, `effect-row` fires inside the callback.
//~ ERROR R-BoundSupply @13
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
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
