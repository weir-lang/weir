// corpus.md §5.Y R-hole-live-linear ❌ W-Hole
//
// Linear `tx` and must-destroy `b` are live across the hole, which reports each, from the flow state and liveness R-Edge reads: what any expression filling it must not abort past unguarded. `n`, also in scope, is dead after the hole and owes nothing, so it is not reported. The hole takes no edge: no R-Edge. Unchecked, the run reaches the hole (ill-formed).
//~ ERROR W-Hole @12
//~ UNCHECKED ill-formed
struct Tx: linear { n: Int }
struct Blob: destruct { n: Int } drop { event("drop") }
fn commit(tx: Tx) -> Int { let n = tx.n; discard tx; n }
fn f(n: Int) -> Int {
    let tx = Tx { n: n };
    let b = Blob { n: 2 };
    let v: Int = ?fill: Int;
    destroy b;
    commit(tx) +% v
}
fn main() -> Int { f(1) }
//| fn f(n: Int) -> Int { let tx = Tx { n: n }; let b = Blob { n: 2 }; let v: Int = ?fill; commit(tx) + v }
