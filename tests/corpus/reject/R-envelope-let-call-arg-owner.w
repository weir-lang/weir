// corpus.md §5.J R-envelope-let-call-arg-owner ❌ R-BoundSupply: a closure bound by a `let` typed `fn(&mut Arena[a]) -> Unit within soft`, called by name on an in-view arena it allocates through; the arena's backing calls a row-less extern (decision 7257)
// Rewritten over an owner from the budget case R-envelope-let-call-arg-budget. Each call of a closure meeting a type written `fn(…) within B` is an entry of its extent, handed what its value arguments carry (R-Envelope clause 12, R-BoundSupply clause 1), whether the closure is a callback parameter or bound by a typed `let`: here the backing `bk`, clause row `{foreign}`. Unchecked, `effect-row` fires at the backing's extern call inside the closure.
//~ ERROR R-BoundSupply @13
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let g: fn(&mut Arena[a]) -> Unit within soft = |x: &mut Arena[a]| -> Unit { let q = alloc_ref(*x, Q { x: 1 }); () };
        g(&mut a);
        1
    }
}
