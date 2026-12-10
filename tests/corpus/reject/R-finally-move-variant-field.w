// corpus.md §5.T R-finally-move-variant-field ❌ W-Move
//~ ERROR W-Move @11
//~ UNCHECKED violation object-liveness
struct N: forget { x: Int }
enum E: forget { Full(N), Empty }
effect Get { tail op get() -> Int; }
handler H(e: E) for Get {
    tail get() { match &self.e { Full(p) => p.x, Empty => 0 } }
    finally[c] {
        let v = match self.e { Full(n) => n.x, Empty => 0 };
        c.get();
        ()
    }
}
fn main() -> Int {
    with c = H(Full(N { x: 3 })) { c.get() }
}
