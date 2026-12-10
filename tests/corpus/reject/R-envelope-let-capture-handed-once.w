// corpus.md §5.J R-envelope-let-capture-handed-once ❌ R-BoundSupply: an unlimited function binds a closure capturing an arena it was handed and allocating through it to a `let` typed `fn() -> Unit within soft`, then calls it; reported at the `let` only (decision 7270)
// Rewritten over an owner from the budget case of this name. The literal brings the handed arena's backing stand-in where it meets the type, reported at the `let` (R-BoundSupply clause 4); its call's run adds nothing the literal did not bring, so the call reports nothing more (`envelope_ran` holds only what the run adds). Unchecked, `effect-row` fires inside the closure.
//~ ERROR R-BoundSupply @10
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn app(v: &mut Arena) -> Unit {
    let g: fn() -> Unit within soft = || -> Unit { let q = alloc_ref(*v, Q { x: 1 }); () };
    g()
}
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let a = arena[bk](); app(&mut a); 1 } }
