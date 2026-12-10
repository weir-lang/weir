// corpus.md §5.J A-bound-carrier-lock-closure-handed-unreclaimed ✅ R-BoundSupply: R-bound-carrier-lock-closure-handed's neighbour: the closure literal allocates through `h`'s own `Alloc` capability and leaves the handed payload alone (decision 7248)
// The closure runs no backing of the handed arena, so nothing it was handed runs in the block; its own allocation charges `aq`, supplied the root `Alloc`, within `soft`. Rewritten over an owner from the budget case of the same name.
//~ OUTCOME value 1
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn h[lk: Lock, aq: Alloc](m: &Mutex[Arena]) -> Unit { within soft { lk.with_lock(m, |x: &mut Arena| -> Unit { let q = new[aq] Q { x: 3 }; forget q }) }; }
fn main[al: Alloc, lk: Lock]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let m = mutex<Arena>(a);
        h[lk, al](&m);
        destroy m;
        1
    }
}
