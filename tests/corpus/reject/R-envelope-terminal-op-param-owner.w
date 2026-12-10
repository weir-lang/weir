// corpus.md §5.J R-envelope-terminal-op-param-owner ❌ R-BoundSupply: a closure supplied for a `terminal` op's parameter typed `within tm` allocates through an arena it captures, over a user backing whose `alloc` calls a row-less extern (decision 7159)
// Rewritten over an owner from the budget case R-envelope-terminal-op-param-budget, which reclaimed a budget holding such an arena. The halting perform enters the op parameter's envelope `tm = names only {} ground {heap, block, halt}`, and the closure carries the arena's backing `s`, which it runs charging nothing, held by its atom and clause row `{Alloc, foreign}` (R-BoundSupply clauses 1, 7). Unchecked, `effect-row` fires at the backing's `alloc` inside the callback.
//~ ERROR R-BoundSupply @14
//~ UNCHECKED violation effect-row
struct S: forget { v: Int }
extern "C" fn poke(a: Int) -> Int { a }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit tm = names only {} ground {heap, block, halt};
effect Die { terminal op die(f: fn() -> Int within tm) -> !; }
handler Fail[pr: Process] for Die { terminal die(f: fn() -> Int within tm) { let x = f(); pr.abort() } }
fn main[pr: Process, al: Alloc]() -> Unit {
    with s = Bk[al] {
        let a = arena[s]();
        with f = Fail[pr] { f.die(|| -> Int { let q = alloc_ref(a, S { v: 1 }); 1 }) };
        pr.abort()
    }
}
