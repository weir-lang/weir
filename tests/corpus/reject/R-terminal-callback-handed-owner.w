// corpus.md §5.O.6 R-terminal-callback-handed-owner ❌ R-Conform: a function handed an `&mut Arena` passes a `terminal` op a closure that allocates through it, the arena's backing looping (decision 6965)
// The callback runs the backing of an owner `mid` was handed, which `mid` cannot see: no caller of `mid` holds its row for the clause unless `mid` is limited without `diverge` (R-BoundSupply clause 4), so the perform is R-Conform (R-Conform clause 6). Unchecked, the run loops inside the clause (fuel).
//~ ERROR R-Conform @9
//~ UNCHECKED inconclusive fuel
struct S: forget { v: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { loop {} } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Die { terminal op die(f: fn() -> Int) -> !; }
handler Fail[pr: Process] for Die { terminal die(f: fn() -> Int) { let x = f(); pr.abort() } }
fn mid[f: Die](m: &mut Arena) -> Unit { f.die(|| -> Int { let q = alloc_ref(*m, S { v: 1 }); 1 }) }
fn main[pr: Process, al: Alloc]() -> Unit {
    with s = Bk[al] {
        let a = arena[s]();
        with f = Fail[pr] { mid[f](&mut a) };
        pr.abort()
    }
}
