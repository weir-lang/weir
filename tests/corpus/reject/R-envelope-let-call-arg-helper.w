// corpus.md §5.J R-envelope-let-call-arg-helper ❌ R-BoundSupply: a closure bound by a `let` typed `fn(&mut Arena[a]) -> Unit within soft`, called by name on an in-view arena, hands its argument to a callee that allocates through it; the arena's backing's clauses call a row-less extern (decision 7270)
// The literal charges nothing of the arena where it meets the type: its parameter has no capability in view, and the callee's summary enters the argument's backing. Its run at the call refills `a` through `bk`, whose clause row `{foreign}` the run adds beyond what the literal did, which `soft` excludes (R-Envelope clause 12, `envelope_ran`). A backing is run, held by its atom and clause row (R-BoundSupply clause 7): the budget of the case this one was rewritten from was charged instead, reported as R-Envelope. Unchecked, `effect-row` fires at the backing's extern call inside the closure.
//~ ERROR R-BoundSupply @14
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(2); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn rh(y: &mut Arena[_]) -> Unit { let q = alloc_ref(*y, Q { x: 1 }); () }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let g: fn(&mut Arena[a]) -> Unit within soft = |x: &mut Arena[a]| -> Unit { rh(x) };
        g(&mut a);
        destroy a;
        1
    }
}
