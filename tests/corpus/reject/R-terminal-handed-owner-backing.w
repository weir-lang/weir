// corpus.md §5.O.1 R-terminal-handed-owner-backing ❌ R-Conform: a `terminal` clause allocates through the arena its op hands it, whose backing's `alloc` loops (decision 6843)
// The arena's refill runs its backing's `alloc` inside the clause, which sees the arena alone: the use charges `Alloc` by name (R-Owner clause 7), and no capability of the clause stands for the backing, so its closed row, `diverge` among it, is out of view, and the termination restriction admits only what the clause sees (R-Conform clause 6). A backing in view is held as the clause's own (A-terminal-owner-token-backing); one handed and left unused runs nothing (A-terminal-handed-owner-unused). Unchecked, the run loops inside the clause (fuel).
//~ ERROR R-Conform @9
//~ UNCHECKED inconclusive fuel
struct S: forget { v: Int }
handler Spin[up: Alloc] for Alloc region up { tail alloc(l: Layout) { loop {} } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Die { terminal op die(a: Arena) -> !; }
handler Fail[pr: Process] for Die {
    terminal die(a: Arena) {
        let b: Box[a] S = with a { new[a.alloc] S { v: 1 } };
        destroy b;
        pr.abort()
    }
}
fn main[pr: Process, al: Alloc]() -> Unit { with s = Spin[al] { let a = arena[s](); with f = Fail[pr] { f.die(a) } } }
