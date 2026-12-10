// corpus.md §5.O.6 R-terminal-release-pool-held-pool ❌ R-Conform: a pool storing a pool with a node is handed to a `terminal` clause that destroys it: the stored pool's release runs its backing's `free`, which loops (decision 6964)
// Rewritten over an owner from the budget case R-terminal-reclaim-retired-arena, which retired the arena into a budget: here an owner holds it. A value holding an owner (R-Owner clause 8) runs that owner's backing where it is released, out of the clause's view, so the termination restriction admits none (R-Conform clause 6). Unchecked, the run loops inside the clause (fuel).
//~ ERROR R-Conform @9
//~ UNCHECKED inconclusive fuel
struct S: forget { v: Int }
handler Spin[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { loop {} } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Die { terminal op die(p: Pool[Pool]) -> !; }
handler Fail[pr: Process] for Die {
    terminal die(p: Pool[Pool]) { destroy p; pr.abort() }
}
fn main[pr: Process, al: Alloc]() -> Unit {
    with s = Spin[al] {
        let q = pool[s]();
        let x = gen_new(q, S { v: 1 });
        let p = pool[al]();
        let g = gen_new(p, q);
        with f = Fail[pr] { f.die(p) }
    }
}
