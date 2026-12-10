// corpus.md §5.K.203 A-fieldloop-concrete-forget-binder ✅ W-FieldLoop: the field binder over a concrete `forget` struct is `forget`, so it instantiates a `forget` bound
// (kills `src/check/reflect.rs:2475:17: delete field destr from struct TypeBoundDecl expression in Checker<'p>::bind_field`; decision 6235) A concrete type's fields are of its kind or a weaker one (R-Kinds): `S` is `forget`, so `f` is. The mutant left `f` unbounded, `destruct`, and `need<f>` was R-TypeBound. Value 0.
//~ OUTCOME value 0
// --- shared setup ---
struct V: forget { x: Int }
struct S: forget { v: V }
fn need<X: forget>() -> Unit {}
fn main() -> Int {
    comptime for f in fields<S>() { need<f>(); };
    0
}
