// corpus.md §5.J R-envelope-lock-let-bound ❌ R-BoundSupply: `with_lock` calls a closure bound by a `let` typed `fn(&mut Arena[a]) -> Unit within soft` on an in-view `Mutex[Arena]` whose arena's backing calls a row-less extern (decision 7257)
// Rewritten over an owner from the budget case of this name. The lock's call of `g` on the payload is a call of `g` (R-Envelope clause 8), so an entry of the envelope its `let` typed, handed the backing of the arena the payload is (R-BoundSupply clause 1). Unchecked, `effect-row` fires inside the closure.
//~ ERROR R-BoundSupply @14
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn main[lk: Lock, al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let g: fn(&mut Arena) -> Unit within soft = |x: &mut Arena| -> Unit { let q = alloc_ref(*x, Q { x: 1 }); () };
        let m = mutex<Arena>(a);
        lk.with_lock(&m, g);
        destroy m;
        1
    }
}
