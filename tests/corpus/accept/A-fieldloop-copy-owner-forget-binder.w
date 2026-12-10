// corpus.md §5.K.203 A-fieldloop-copy-owner-forget-binder ✅ W-FieldLoop: the field binder of a `copy` reflected parameter is `forget`, as the parameter is, so it instantiates a `forget` bound
// Decision 6234 (W-FieldLoop clause 2): a `copy` parameter is `forget` (R-Kinds), and so is each of its fields. The binder took the parameter's written `destr` bound only, none here, so `f` was `destruct` and `need<f>` was R-TypeBound. Value 0.
//~ OUTCOME value 0
// --- shared setup ---
struct S: forget copy { a: Int }
fn need<X: forget>() -> Unit {}
fn eat<T: copy reflect struct()>() -> Int {
    comptime for f in fields<T>() { need<f>(); };
    0
}
fn main() -> Int { eat<S>() }
