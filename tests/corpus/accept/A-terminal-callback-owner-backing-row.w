// corpus.md §5.O.6 A-terminal-callback-owner-backing-row ✅ R-Conform: R-terminal-callback-owner-backing's neighbour: the backing forwards to the root `Alloc`, which terminates (decision 6965)
// The callback runs the arena's backing inside the `terminal` clause, and its clauses take no `diverge`: the termination restriction admits it. The clause halts.
//~ OUTCOME halt "abort"
struct S: forget { v: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Die { terminal op die(f: fn() -> Int) -> !; }
handler Fail[pr: Process] for Die { terminal die(f: fn() -> Int) { let x = f(); pr.abort() } }
fn main[pr: Process, al: Alloc]() -> Unit {
    with s = Bk[al] {
        let a = arena[s]();
        with f = Fail[pr] { f.die(|| -> Int { let q = alloc_ref(a, S { v: 1 }); 1 }) };
        pr.abort()
    }
}
