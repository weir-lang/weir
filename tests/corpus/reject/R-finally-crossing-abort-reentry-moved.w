// corpus.md §5.L.5 R-finally-crossing-abort-reentry-moved ❌ W-Move: an abort crossing a `with` runs its `finally` on the abort's own path, where `finally[c]` has moved `self.x` out, and that `finally` re-enters the clause that reads it
// Inside `H`'s `finally[c]`, the `raise` path moves `self.x` out and throws to `Catch` across the `with` of `Fin[c]`, whose `finally` performs `c.peek()`, re-entering `H`'s clause, which matches on `&self.x` (object-liveness monitor). Weir runs a `with`'s `finally` on each abort path crossing it, on that path's state (`leave_with`'s `unwind_past`); `KW.check` ran it only at the `with`'s normal exit, whose path restores `self.x`, and accepted (decision 3751).
//~ ERROR W-Move @17
//~ UNCHECKED violation object-liveness
enum E: forget { A(Int), B }
effect Act { tail op peek() -> Int; }
effect Op2 { tail op nop() -> Unit; }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
handler Fin[c: Act] for Op2 {
    tail nop() { () }
    finally { c.peek(); () }
}
handler H(mut x: E) for Act {
    tail peek() { match &self.x { A(n) => *n, B => 0 } }
    finally[c] {
        with t = Catch {
            with g = Fin[c] {
                let y = self.x;
                if coin() { forget y; t.throw("out") } else { self.x = y; () }
            }
        }
    }
}
fn main() -> Int {
    with h = H(A(3)) { h.peek() }
}
