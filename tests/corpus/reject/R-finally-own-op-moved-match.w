// corpus.md §5.L.5 R-finally-own-op-moved-match ❌ W-Move

// R-finally-own-op-moved inside Kernel W₄: `finally[c]` moves the enum field `self.x` out, then performs `c.peek()`, whose clause matches on `&self.x` (object-liveness monitor). Decision 532: `check₂` rejects the entry of its own instance after the move (`Ctx.reentryOk`).
//~ ERROR W-Move @10
//~ UNCHECKED violation object-liveness
enum E: forget { A(Int), B }
effect Act { tail op peek() -> Int; }
handler H(x: E) for Act {
    tail peek() { match &self.x { A(n) => *n, B => 0 } }
    finally[c] { let y = self.x; forget y; c.peek(); () }
}
fn main() -> Int {
    with h = H(A(3)) { h.peek() }
}
