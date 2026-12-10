// corpus.md §5.O.6 R-terminal-release-handed-arena ❌ R-Conform: a `terminal` clause destroys the arena its op hands it, holding a chunk, whose backing's `free` loops (decision 6842)
// Rewritten over an owner from the budget case R-terminal-reclaim-handed-budget. The release runs the backing's `free` inside the clause, which sees only the `Arena`: no capability of its own stands for the backing, so its closed row, `diverge` among it, is out of view, and the termination restriction admits only what the clause sees (R-Conform clause 6). A clause handed the arena and leaving it to the halt is A-terminal-handed-owner-unused. Unchecked, the run loops inside the clause (fuel).
//~ ERROR R-Conform @9
//~ UNCHECKED inconclusive fuel
struct S: forget { v: Int }
handler Spin[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { loop {} } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Die { terminal op die(a: Arena) -> !; }
handler Fail[pr: Process] for Die {
    terminal die(a: Arena) { destroy a; pr.abort() }
}
fn main[pr: Process, al: Alloc]() -> Unit {
    with s = Spin[al] {
        let a = arena[s]();
        let x = alloc_ref(a, S { v: 1 });
        with f = Fail[pr] { f.die(a) }
    }
}
