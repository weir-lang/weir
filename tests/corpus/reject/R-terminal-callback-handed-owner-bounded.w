// corpus.md §5.O.6 R-terminal-callback-handed-owner-bounded ❌ R-BoundSupply: as R-terminal-callback-handed-owner, with `mid` limited without `diverge`: its caller holds the arena's backing at the call (decision 6965)
// `mid` runs within the termination restriction, so the perform admits the backing it cannot see, and `main`'s call holds the arena's backing, whose `alloc` loops, against `mid`'s limit (R-BoundSupply clauses 2, 4). Unchecked, the run loops inside the clause (fuel).
//~ ERROR R-BoundSupply @14
//~ UNCHECKED inconclusive fuel
struct S: forget { v: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { loop {} } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Die { terminal op die(f: fn() -> Int) -> !; }
handler Fail[pr: Process] for Die { terminal die(f: fn() -> Int) { let x = f(); pr.abort() } }
limit tm = names any ground {heap, block, io, halt, thread, foreign};
fn mid[f: Die](m: &mut Arena) -> Unit within tm { f.die(|| -> Int { let q = alloc_ref(*m, S { v: 1 }); 1 }) }
fn main[pr: Process, al: Alloc]() -> Unit {
    with s = Bk[al] {
        let a = arena[s]();
        with f = Fail[pr] { mid[f](&mut a) };
        pr.abort()
    }
}
