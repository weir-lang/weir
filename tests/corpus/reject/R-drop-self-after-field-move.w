// corpus.md §5.K.1 R-drop-self-after-field-move ❌ W-Move, R-Escape

// Once drop glue moved `self.a` out, `&self` names a partly moved value (W-Move, as `&o` does for a local), and `r` depends on the moved field (decision 260). Object-liveness monitor.
//~ ERROR W-Move @11
//~ ERROR R-Escape @12
//~ UNCHECKED violation object-liveness
struct Inner: destruct { n: Int } drop { event("inner") }
struct Pair: destruct { a: Inner, k: Int } drop {
    let x = self.a;
    destroy x;
    let r = &self;
    let n = r.a.n;
    ()
}
fn main() -> Unit { let o = Pair { a: Inner { n: 1 }, k: 0 }; destroy o }
