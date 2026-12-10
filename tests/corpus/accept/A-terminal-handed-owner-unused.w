// corpus.md §5.O.1 A-terminal-handed-owner-unused ✅ R-Conform: R-terminal-handed-owner-backing's neighbour: the `terminal` clause is handed the arena and never uses it, so it runs no backing (decision 6843)
// Only a use of the owner (an allocation through it, its release) runs its backing; holding it runs nothing, and an `Arena` is `forget`, so the halt drops it unseen.
//~ OUTCOME halt "abort"
struct S: forget { v: Int }
handler Spin[up: Alloc] for Alloc region up { tail alloc(l: Layout) { loop {} } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Die { terminal op die(a: Arena) -> !; }
handler Fail[pr: Process] for Die { terminal die(a: Arena) { pr.abort() } }
fn main[pr: Process, al: Alloc]() -> Unit { with s = Spin[al] { let a = arena[s](); with f = Fail[pr] { f.die(a) } } }
