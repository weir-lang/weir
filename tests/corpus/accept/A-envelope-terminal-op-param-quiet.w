// corpus.md §5.J A-envelope-terminal-op-param-quiet ✅ R-BoundSupply: R-envelope-terminal-op-param-owner's neighbour: the closure supplied for the `terminal` op's parameter leaves the arena alone (decision 7159)
// Rewritten over an owner from the budget case of this name. The closure carries nothing, so `tm` holds it; the clause halts the process.
//~ OUTCOME halt "abort"
struct S: forget { v: Int }
extern "C" fn poke(a: Int) -> Int { a }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit tm = names only {} ground {heap, block, halt};
effect Die { terminal op die(f: fn() -> Int within tm) -> !; }
handler Fail[pr: Process] for Die { terminal die(f: fn() -> Int within tm) { let x = f(); pr.abort() } }
fn main[pr: Process, al: Alloc]() -> Unit {
    with s = Bk[al] {
        let a = arena[s]();
        with f = Fail[pr] { f.die(|| -> Int { 1 }) };
        pr.abort()
    }
}
