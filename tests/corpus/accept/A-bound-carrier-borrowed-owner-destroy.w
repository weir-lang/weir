// corpus.md §5.J A-bound-carrier-borrowed-owner-destroy ✅ R-BoundSupply: a `within` block destroys a struct whose field borrows an in-view `Option<Arena>` over a user backing whose clauses call a row-less extern (decision 7168)
// Destroying a value destroys what it holds by value or through an owning pointer, never what it borrows (`Shape::released`, the borrow's `owned: false`): the arena's release does not run here, so the block holds nothing of `bk`. Rewritten over an owner from the budget case A-bound-carrier-borrowed-budget-destroy.
//~ OUTCOME value 1
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
struct Hb: destruct { r: &mut Option<Arena>, k: Int }
limit soft = names only {Free, Lock} ground {heap, block};
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let y = alloc_ref(a, Q { x: 1 });
        let v = Some<Arena>(a);
        let h = Hb { r: &mut v, k: 1 };
        within soft { destroy h };
        destroy v;
        1
    }
}
