// corpus.md §5.L.4 A-callback-fn-arg-twice ✅ R-Store clause 4: a `fn` argument hands a callee nothing it can store, so `visit(v, f); visit(v, f)` leaves `v` reaching nothing of `f`'s
// A `fn` value is never stored (W-FnValue clause 3) and its code stores no borrow where it is handed on (W-ClosureBorrow clause 5); the first call's write-back made `v` reach `*f`, so the second handed `v` beside what it reached (decision 1021; R-Loan before; value 25).
//~ OUTCOME value 25
fn visit<V>(p: &mut V, f: fn(&mut V) -> Unit) -> Unit { f(p) }
fn twice<V>(v: &mut V, f: fn(&mut V) -> Unit) -> Unit { visit<V>(v, f); visit<V>(v, f) }
fn main() -> Int {
    let x = 1;
    twice<Int>(&mut x, |v: &mut Int| -> Unit { *v = *v *% 5; });
    x
}
