// corpus.md §5.U R-finally-return-skips-box ❌ W-ExplicitDrop
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop

// `return ()` inside `finally` before destroying handler state `self.b: Box[_] N` leaves the box undestroyed when `with` finishes (W-ExplicitDrop).
struct N: forget { x: Int }
effect E { tail op ping() -> Unit; }
handler H(b: Box[_] N) for E { tail ping() { () } finally { return () } }
fn main[alloc: Alloc]() -> Int {
    with h = H(new[alloc] N { x: 1 }) { h.ping() };
    0
}
