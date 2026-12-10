// corpus.md §5.J R-envelope-lock-param-within-handed ❌ R-BoundSupply: inside `within soft`, `with_lock` calls a callback parameter typed `within soft` on a handed `&Mutex[Pool]` (decisions 7249, 7257)
// Rewritten over an owner from the budget case of this name, whose payload borrowed a budget. The pool was handed to `crit`, so its backing is out of view: a stand-in, admitted at the entry of `f`'s envelope, and in the block, only where `crit` is itself within `soft` (R-BoundSupply clauses 1, 4); both are reported on its line. Unchecked, `effect-row` fires inside the callback.
//~ ERROR R-BoundSupply @9
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn crit[lk: Lock](m: &Mutex[Pool], f: fn(&mut Pool) -> Unit within soft) -> Unit { within soft { lk.with_lock(m, f) } }
fn main[lk: Lock, al: Alloc]() -> Int {
    with bk = Bk[al] {
        let m = mutex(pool[bk]());
        crit[lk](&m, |q: &mut Pool| -> Unit { let g = gen_new(*q, Q { x: 1 }); () });
        destroy m;
        1
    }
}
