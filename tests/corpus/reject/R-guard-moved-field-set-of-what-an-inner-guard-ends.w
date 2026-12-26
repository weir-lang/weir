// corpus.md §5.K.207 R-guard-moved-field-set-of-what-an-inner-guard-ends ❌ W-GuardMoved: the inner guard of the same abort destroys `s`, a field of which the outer one sets
// Found by the fuzzer, beside the self-hosted check: a guard that sets a field needs what holds it.
//~ ERROR W-GuardMoved @10
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
struct S: destruct { a: Box[heap] P, b: Int }
fn main[al: Alloc, f: Free, t: Throw]() -> Int {
    let s: S = uninit;
    s.a = new[al] P { x: 1 };
    { t.throw("m") on_abort { s.b = 7; destroy s; } } on_abort { s.b = 2 };
    0
}
