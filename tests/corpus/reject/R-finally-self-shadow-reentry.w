// corpus.md §5.L.5 R-finally-self-shadow-reentry ❌ W-Name, W-Move

// R-finally-own-op-moved-match with a local `self` that shadows `finally`'s own before `c.peek()`, whose clause matches on `&self.x` after `finally` moved it out (object-liveness monitor). weir rejects the binder (W-Name) and the entry (W-Move); the model's `check₂` found `finally`'s `self` by its name, so the shadow hid it from the re-entry check and `check₂` accepted (decision 793).
//~ ERROR W-Move @11
//~ ERROR W-Name @11
//~ UNCHECKED violation object-liveness
enum E: forget { A(Int), B }
effect Act { tail op peek() -> Int; }
handler H(x: E) for Act {
    tail peek() { match &self.x { A(n) => *n, B => 0 } }
    finally[c] { let y = self.x; forget y; let self = 1; c.peek(); () }
}
fn main() -> Int {
    with h = H(A(3)) { h.peek() }
}
