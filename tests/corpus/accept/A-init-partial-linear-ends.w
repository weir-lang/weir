// corpus.md §5.K.33 A-init-partial-linear-ends ✅ R-Init: a linear local whose fields are only partly initialised ends with nothing to consume
// (kills `src/interp/place.rs:624:13: delete match arm Value::Obj(o) in M<'a, 'p, 't>::uninit_in`) `s.a` is set but `s.b` never is, so `s` was never a value: its scope end drops nothing, where a value held whole in an object field would reach the linear monitor (value 0).
//~ OUTCOME value 0
struct L: linear { a: Int, b: Int }
fn main() -> Int {
    let s: L = uninit;
    s.a = 1;
    0
}
