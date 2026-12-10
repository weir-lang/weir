// corpus.md §5.K.13 R-migrate-state-owner-param2 ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// R-migrate-state-owner-param two calls down: `u2` hands the arena on to `u`, whose `with` holds it in `K`'s state across `wait()`; the held parameter passes through `u2`'s summary to `main`'s call (decision 8290). Migration monitor.
//~ ERROR R-Migrate @17
//~ UNCHECKED violation migration
struct P: forget copy { x: Int }
effect E { tail op e() -> Unit; }
handler K(o: Arena) for E { tail e() { () } }
fn wait[mv: Io]() -> Unit { shield { mv.readable() } }
handler Ex[up: Alloc](mut n: Int) for Alloc region up {
    tail alloc(l: Layout) { self.n = self.n +% 1; up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn u[mv: Io](o: Arena) -> Int { with k = K(o) { wait[mv](); 1 } }
fn u2[mv: Io](o: Arena) -> Int { u[mv](o) }
fn main[al: Alloc]() -> Int { with mv = WorkStealing {
    with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); u2[mv](o) }
} }
