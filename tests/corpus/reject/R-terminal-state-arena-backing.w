// corpus.md §5.O.6 R-terminal-state-arena-backing ❌ R-Conform: a `terminal` clause allocates through the arena in its handler's state, whose backing's `alloc` loops (decisions 6842, 6844)
// Rewritten over an owner from the budget case R-terminal-reclaim-state-budget: the constructor argument brought the arena, so the clause sees its backing only as the field's stand-in (R-BoundSupply clause 4), out of view, and its closed row, `diverge` among it, with it (R-Conform clause 6). Unchecked, the run loops inside the clause (fuel).
//~ ERROR R-Conform @9
//~ UNCHECKED inconclusive fuel
struct S: forget { v: Int }
handler Spin[up: Alloc] for Alloc region up { tail alloc(l: Layout) { loop {} } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Die { terminal op die() -> !; }
handler Fail[pr: Process](a: Arena) for Die {
    terminal die() { let q = alloc_ref(self.a, S { v: 1 }); pr.abort() }
}
fn main[pr: Process, al: Alloc]() -> Unit {
    with s = Spin[al] {
        let a = arena[s]();
        with f = Fail[pr](a) { f.die() }
    }
}
