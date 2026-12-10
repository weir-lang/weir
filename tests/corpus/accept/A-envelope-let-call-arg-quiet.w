// corpus.md §5.J A-envelope-let-call-arg-quiet ✅ R-BoundSupply: R-envelope-let-call-arg-owner's neighbour: the arena's backing runs nothing but the root's (decision 7257)
// Rewritten over an owner from the budget case of this name. The call of `g` enters the envelope its `let` typed, handed the backing of the arena its argument borrows, whose clause row is within `soft`.
//~ OUTCOME value 1
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let g: fn(&mut Arena[a]) -> Unit within soft = |x: &mut Arena[a]| -> Unit { let q = alloc_ref(*x, Q { x: 1 }); () };
        g(&mut a);
        1
    }
}
