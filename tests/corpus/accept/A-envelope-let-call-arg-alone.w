// corpus.md §5.J A-envelope-let-call-arg-alone ✅ R-BoundSupply: R-envelope-let-call-arg-owner's neighbour: the closure leaves its argument alone, so its call runs nothing of what the arena carries, though the arena's backing calls a row-less extern (decision 7257)
// Rewritten over an owner from the budget case of this name. A closure literal's body runs at its call, so the envelope holds what that run runs beyond what the literal itself does (`envelope_ran`), not every carrier its argument has, as for a callback parameter, whose body is unseen.
//~ OUTCOME value 1
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let g: fn(&mut Arena[a]) -> Unit within soft = |x: &mut Arena[a]| -> Unit { () };
        g(&mut a);
        1
    }
}
