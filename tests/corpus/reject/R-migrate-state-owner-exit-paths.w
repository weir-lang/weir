// corpus.md §5.K.13 R-migrate-state-owner-exit-paths ❌ R-Bound: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// The other code that runs between the body and the state's release at the `with`'s exit, each moving the task: a guard on an abort path leaving the `with` (`viaguard`), a nested `with`'s `finally` (`vianested`), an abort crossing it (`viaabortnested`), an abort crossing the holder's own `finally` (`viaabortown`). Each `viaX` holds its parameter, so each `tN`'s call is refused (decision 8290). Migration monitor.
//~ ERROR R-Bound @27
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
effect F { raise op fail() -> Int; }
handler Fl for F { raise fail() { 0 } }
effect EJ { tail op j() -> Unit; }
handler J[mv: Io] for EJ { tail j() { () } finally { wait[mv]() } }
handler KF[mv: Io](o: Arena) for E { tail e() { () } finally { wait[mv]() } }
fn viaguard[mv: Io](o: Arena) -> Int { with f = Fl { with k = K(o) { let x = f.fail() on_abort { wait[mv]() }; x } } }
fn vianested[mv: Io](o: Arena) -> Int { with k = K(o) { with j = J[mv] { 1 } } }
fn viaabortnested[mv: Io](o: Arena) -> Int { with f = Fl { with k = K(o) { with j = J[mv] { f.fail() } } } }
fn viaabortown[mv: Io](o: Arena) -> Int { with f = Fl { with k = KF[mv](o) { f.fail() } } }
fn t1[al: Alloc, mv: Io]() -> Int { with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); viaguard[mv](o) } }
fn t2[al: Alloc, mv: Io]() -> Int { with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); vianested[mv](o) } }
fn t3[al: Alloc, mv: Io]() -> Int { with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); viaabortnested[mv](o) } }
fn t4[al: Alloc, mv: Io]() -> Int { with b = Ex[al](0) { let o = arena[b](); let q = alloc_ref(o, P { x: 1 }); viaabortown[mv](o) } }
fn main[al: Alloc]() -> Int { with mv = WorkStealing { t1[al, mv]() +% t2[al, mv]() +% t3[al, mv]() +% t4[al, mv]() } }
