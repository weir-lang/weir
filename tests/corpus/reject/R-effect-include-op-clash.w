// corpus.md §5.A R-effect-include-op-clash ❌ W-Name: `effect Host : Clock + Wall`, and `Clock` and `Wall` each declare an op `now`: a capability of `Host` would have two, so the later parent, `Wall`, is W-Name
// Decision 4177. Two different effects bringing one op name is the "op declared twice" of W-Name, reported at the parent that brought the second; an ancestor two parents share (a diamond) brings its ops once and is no clash (A-effect-include-two-parents).
//~ ERROR W-Name @8
// --- shared setup ---
effect Clock { tail op now() -> Int; }
effect Wall { tail op now() -> Int; }
effect Host : Clock
    + Wall { tail op log() -> Unit; }
fn main() -> Int { 0 }
//| effect Clock { fn now() -> Int; }
//| effect Wall { fn now() -> Int; }
//| effect Host : Clock + Wall { fn log(); }
