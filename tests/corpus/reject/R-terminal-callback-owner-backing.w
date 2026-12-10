// corpus.md §5.O.6 R-terminal-callback-owner-backing ❌ R-Conform: a closure passed to a `terminal` op allocates through an arena it captures, whose backing's `alloc` loops (decision 6965)
// The clause runs its callback argument under its halting frame, and the callback runs the arena's backing, which its own effect charges nothing for (the row was charged where the arena was made): the perform holds the backing as every restricting extent holds what runs in it (R-Owner clause 7), so its `diverge` is R-Conform at the perform, blamed on the backing (R-Conform clause 6). Before, the perform held only the closure's own edges and `diverge`. Unchecked, the run loops inside the clause (fuel).
//~ ERROR R-Conform @12
//~ UNCHECKED inconclusive fuel
struct S: forget { v: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { loop {} } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Die { terminal op die(f: fn() -> Int) -> !; }
handler Fail[pr: Process] for Die { terminal die(f: fn() -> Int) { let x = f(); pr.abort() } }
fn main[pr: Process, al: Alloc]() -> Unit {
    with s = Bk[al] {
        let a = arena[s]();
        with f = Fail[pr] { f.die(|| -> Int { let q = alloc_ref(a, S { v: 1 }); 1 }) };
        pr.abort()
    }
}
