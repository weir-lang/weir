// corpus.md §5.K.7 R-fnvalue-field-arg ❌ W-FnValue

// `apply(s.f)` passes a `fn` value read out of a field: `apply`'s envelope excludes A while its `tx` is live, and the stored closure throws (linear monitor). `s.f` passed straight to a call has no summary: `apply`'s envelope excludes A while `tx` is live, and the stored closure throws.
//~ ERROR W-FnValue @14
//~ UNCHECKED violation linear
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct Tx: linear {}
fn rollback(t: Tx) -> Unit { discard t }
fn apply(g: fn() -> Unit) -> Unit { let tx = Tx {}; g(); rollback(tx) }
struct S: forget { f: fn() -> Unit }
fn main() -> Unit {
    with t = Catch {
        let s = S { f: || -> Unit { t.throw("x") } };
        apply(s.f)
    }
}
