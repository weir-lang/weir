// corpus.md §5.S.2 R-handle-mut-closure-state-writer ❌ W-Type: a closure handed `run0` in a clause writes `*(*self.h).r`, through the `&mut` an `Rc` in the handler's state holds; the clause reads through `self.h` after (Finding 7379's family)
// The `&mut` is reached past the `Rc` handle the state holds, a shared borrow there: the write in the closure is W-Type (decision 82, K1; decision 7713), whichever route the closure takes to run, where R-Loan had to record the closure's write and end the clause's entry loan where it is handed on (hole 7379; that report was deleted, decision 7770). Unchecked, frozen-referent reports the read. Neighbour: A-handle-mut-closure-state-payload-in-place.
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn run0(g: fn() -> Unit) -> Unit { g() }
effect Poke { tail op poke() -> Int; }
handler HP(mut h: &Rc[heap] S2) for Poke { tail poke() { run0(|| -> Unit { *(*self.h).r = 5; }); *(*self.h).r } }
fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); let v = with c0 = HP(&b) { c0.poke() }; destroy b; v }
