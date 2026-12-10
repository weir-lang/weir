// corpus.md §5.K.62 R-guard-clause-escape-after-move ❌ W-GuardMoved: as A-guard-clause-escape-before-move with `let q = p` before `h.decode()`: the clause's escape runs the guard after `p` moved
// The escape is checked at `h.decode()` (decision 724), where `p` is moved, and the diagnostic names the perform. Object-liveness monitor.
//~ ERROR W-GuardMoved @12
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
effect D { fallible op decode() -> Int; }
handler Dec[t: Throw] for D { fallible decode() { t.throw("x"); 1 } }
handler Catch for Throw { raise throw(m: Str) { event("caught"); 0 } }
fn main() -> Int {
    let p = P { x: 5 };
    with t = Catch {
        { with h = Dec[t] { let q = p; let n = h.decode(); q.x +% n } } on_abort { event("guard"); let z = p.x; forget z; }
    }
}
