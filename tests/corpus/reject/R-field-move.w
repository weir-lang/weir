// corpus.md §5.K.1 R-field-move ❌ W-Move Moving a field out of a struct leaves the parent naming a moved-out place

// --- shared setup ---
struct Inner: destruct { n: Int } drop { event("inner") }
struct Pair: destruct { a: Inner }
// --- case ---

//~ ERROR W-Move @12
//~ UNCHECKED violation object-liveness
fn main() -> Int {
    let p = Pair { a: Inner { n: 1 } };
    let x = p.a;
    destroy x;
    let n = p.a.n;
    destroy p;
    n
}
//| let x = p.a; destroy x;
//| let n = p.a.n;
