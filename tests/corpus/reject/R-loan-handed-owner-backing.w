// corpus.md §5.S.2 R-loan-handed-owner-backing ❌ R-Loan: an arena handed on by value, whose backing's `free` writes `x` when the callee destroys it, ends a shared loan of `x` live across the call (hole 6580)
// `f(a)` is handed `a` by value; its type holds no `&mut`, but the backing `h` it depends on holds `&mut x`, and its release runs `Wr`'s `free`, which writes `x`, in `f`, so the call ends `w`'s loan `&x` (R-Loan clause 15) and `*w` is R-Loan. Rewritten over an owner from the budget case whose retired value's glue wrote `x`. Unchecked, `f`'s `destroy a` runs `Wr`'s `free`, and `*w` reads the 5 it wrote: frozen-referent (decision 6582).
//~ ERROR R-Loan @14
//~ UNCHECKED violation frozen-referent
struct Q: forget copy { x: Int }
handler Wr[up: Alloc](mut m: &mut Int) for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(mm: Mem[_]) { *self.m = 5; up.free(mm) } tail resize(mm: &mut Mem[_], l: Layout) { up.resize(mm, l) } }
fn f(a: Arena) -> Unit { destroy a }
fn main[al: Alloc]() -> Int {
    let x = 1;
    with h = Wr[al](&mut x) {
        let a = arena[h]();
        let q = alloc_ref(a, Q { x: 1 });
        let w = &x;
        f(a);
        *w
    }
}
