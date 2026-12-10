// corpus.md §5.J A-bound-carrier-lock-closure-handed-borrowed-alone ✅ R-BoundSupply: R-bound-carrier-lock-closure-handed-borrowed's neighbour: the closure leaves the handed payload alone, so it runs no backing (decisions 7248, 7258)
// No stand-in is made, so the block holds nothing it was handed, though the arena's backing calls a row-less extern. Rewritten over an owner from the budget case of the same name.
//~ OUTCOME value 1
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn h[lk: Lock](m: &Mutex[&mut Option<Arena>]) -> Unit { within soft { lk.with_lock(m, |x: &mut &mut Option<Arena>| -> Unit { () }) } }
fn main[al: Alloc, lk: Lock]() -> Int {
    with bk = Bk[al] {
        let v = Some<Arena>(arena[bk]());
        let m = mutex<&mut Option<Arena>>(&mut v);
        h[lk](&m);
        destroy m;
        destroy v;
        1
    }
}
