// corpus.md §5.O.6 A-terminal-callback-handed-owner-bounded-row ✅ R-BoundSupply: R-terminal-callback-handed-owner-bounded's neighbour: the backing forwards to the root `Alloc`, within `mid`'s limit (decision 6965)
// `main` holds the arena's backing against `mid`'s limit at the call, and its clause row takes no `diverge`. The clause halts.
//~ OUTCOME halt "abort"
struct S: forget { v: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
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
