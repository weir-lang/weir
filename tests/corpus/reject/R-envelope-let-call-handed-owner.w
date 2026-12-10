// corpus.md §5.J R-envelope-let-call-handed-owner ❌ R-BoundSupply: an unlimited function calls a closure bound by a `let` typed `fn(&mut Arena[v]) -> Unit within soft` on an arena it was handed, which the closure allocates through; the arena's backing calls a row-less extern (decision 7270)
// Rewritten over an owner from the budget case R-envelope-let-call-handed-budget. The literal reaches nothing this code was handed where it meets the type; its run at the call allocates through `v`, a stand-in for a backing this code does not see. That stand-in is what the run adds beyond what the literal did, admitted only where this function is itself within `soft` (R-BoundSupply clause 4, `envelope_ran`). Unchecked, `effect-row` fires inside the closure.
//~ ERROR R-BoundSupply @11
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn app(v: &mut Arena) -> Unit {
    let g: fn(&mut Arena[v]) -> Unit within soft = |x: &mut Arena[v]| -> Unit { let q = alloc_ref(*x, Q { x: 1 }); () };
    g(v)
}
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let a = arena[bk](); app(&mut a); 1 } }
