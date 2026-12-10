// corpus.md §5.K.13 R-migrate-state-owner-param ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// `mid` moves the arena it is handed into `K`'s state and then lets `wait()` move the task to another thread; the `with`'s exit releases the state there, giving the arena's chunks back to `Ex`, an exclusive instance made on the first thread. The state is an owner released past the point (R-Migrate clause 5, R-With clause 14), so `mid` holds its parameter and `main`'s call, whose argument is backed by `b`, is refused (decision 8290). Migration monitor.
//~ ERROR R-Migrate @16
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
fn mid[mv: Io](o: Arena) -> Int { with k = K(o) { wait[mv](); 1 } }
fn main[al: Alloc]() -> Int { with mv = WorkStealing {
    with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); mid[mv](o) }
} }
