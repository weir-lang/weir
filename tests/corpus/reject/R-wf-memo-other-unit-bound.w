// corpus.md §5.K.201 R-wf-memo-other-unit-bound ❌ R-TypeBound: a type well-formed under one function's type parameters is checked again under another's
// `W<T>` holds in `f`, whose `T: copy` (a `copy` type is `forget`), and misses both of `W`'s bounds in `g`, whose `T` is unbounded. The well-formedness memo is kept per unit and type-parameter stamp (decision 6042, `WfMemo`), so `g`'s `W<T>` is walked under `g`'s `T`. (kills `src/check/mod.rs:1086:34: replace != with == in Checker<'p>::check_ty_wf_in`: the memo was never reset, so `f`'s `W<T>` answered `g`'s and the program was accepted)
//~ ERROR R-TypeBound @8
struct W<X: copy>: forget { n: Int }
fn f<T: copy>(a: W<T>) -> Int {
    0
}
fn g<T>(a: W<T>) -> Int {
    0
}
fn main() -> Int {
    0
}
