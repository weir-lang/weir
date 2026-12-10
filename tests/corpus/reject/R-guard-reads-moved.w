// corpus.md §5.K.9 R-guard-reads-moved ❌ W-GuardMoved
// The guard only reads `a`, but the guarded expression moved it before the abort (object-liveness monitor).
//~ ERROR W-GuardMoved @8
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
fn main[t: Throw]() -> Int {
    let a = P { x: 1 };
    let v = { let c = a; t.throw("x"); 1 } on_abort { event("guard"); let n = a.x; () };
    v
}
//| let v = { let c = a; t.throw("x"); 1 } on_abort { let n = a.x; () };
