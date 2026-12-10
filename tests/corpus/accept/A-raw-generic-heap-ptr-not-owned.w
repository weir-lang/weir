// corpus.md §5.K.50 A-raw-generic-heap-ptr-not-owned ✅ R-Kinds: a generic struct owns the values only its own storage holds (`Ptr[home] T`), so a `Ptr[heap]` to a linear value, as a field or a type argument, leaves it `forget` (value 0)
// (kills `src/check/index.rs:852:69: replace match guard r == HOME with true in Index<'p>::destr_in`, `src/check/index.rs:852:71: replace == with != in Index<'p>::destr_in`, `src/check/index.rs:855:66: replace match guard r == HOME with true in Index<'p>::destr_in`) `W<Ptr[heap] Tok>`'s field is its argument as written, `S<Tok>`'s an instantiated `Ptr[heap] T`; `f` and `g` may leave them unconsumed.
//~ OUTCOME value 0
struct Tok: linear { n: Int }
struct W<T>: forget { x: T }
struct S<T: linear>: forget { p: Ptr[heap] T }
fn f(w: W<Ptr[heap] Tok>) -> Int { 0 }
fn g(s: S<Tok>) -> Int { 0 }
fn main() -> Int { 0 }
