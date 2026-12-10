// corpus.md §5.K.8 R-guard-nested-double ❌ W-GuardMoved

// One abort crosses both guards, and both destroy `g` (object-liveness monitor). One abort crosses both guards: the inner one destroys `g`, then the outer one destroys it again.
//~ ERROR W-GuardMoved @9
//~ UNCHECKED violation object-liveness
struct G: destruct { n: Int } drop { event("drop") }
fn main[t: Throw]() -> Int {
    let g = G { n: 1 };
    let v = { t.throw("x") on_abort { destroy g; }; 1 } on_abort { destroy g; };
    destroy g;
    v
}
//| let v = { t.throw("x") on_abort { destroy g; }; 1 } on_abort { destroy g; };
