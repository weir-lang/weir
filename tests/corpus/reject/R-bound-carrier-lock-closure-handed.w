// corpus.md §5.J R-bound-carrier-lock-closure-handed ❌ R-BoundSupply: a function's `within` block calls `with_lock` on its `&Mutex[Arena]` parameter with a closure literal allocating through its `&mut` parameter; the arena's backing, out of view, calls a row-less extern (decision 7248)
// The closure's allocation through its parameter runs the backing of an owner this code was handed, its stand-in naming the payload once the body has run (`run_closure_here`, R-BoundSupply clause 4): `h` is not itself within `soft`, so no caller holds it. Rewritten over an owner from the budget case of the same name. Unchecked, `effect-row` fires inside the block at the backing's extern call.
//~ ERROR R-BoundSupply @9
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn h[lk: Lock](m: &Mutex[Arena]) -> Unit { within soft { lk.with_lock(m, |x: &mut Arena| -> Unit { let y = alloc_ref(*x, Q { x: 1 }); () }) }; }
fn main[al: Alloc, lk: Lock]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let m = mutex<Arena>(a);
        h[lk](&m);
        destroy m;
        1
    }
}
