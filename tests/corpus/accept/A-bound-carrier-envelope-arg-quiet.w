// corpus.md §5.J A-bound-carrier-envelope-arg-quiet ✅ R-BoundSupply: R-bound-carrier-envelope-arg's neighbour: the arena's backing runs nothing of its own, so the callback typed `within soft` handed the arena holds its clause row, within `soft` (decision 7156)
// The argument's carrier `bk` has the root `Alloc`'s closed clause row, within `soft`. Rewritten over an owner from the budget case of the same name.
//~ OUTCOME value 1
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let f: fn(Arena) -> Unit within soft = |x: Arena| -> Unit { let y = alloc_ref(x, Q { x: 1 }); destroy x };
        let a = arena[bk]();
        f(a);
        1
    }
}
