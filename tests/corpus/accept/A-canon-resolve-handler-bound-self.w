// corpus.md §5.W.17 A-canon-resolve-handler-bound-self ✅ R-Canon: a canonical handler whose parameter's `canon` bound is at its declaration's own `Self` (`A: canon(Run)` at `W<T>` for `Run<W<T>>`) resolves, as a recursive call does
// Decision 11643 (R-Canon clause 5): the handler installs what its parameter's bound names only where a clause asks for it, so a requirement it meets by the one being resolved is met; a trait capability, nested in each installation, is not (R-canon-resolve-handler-self). Value 1.
//~ OUTCOME value 1
struct Z: forget {}
struct W<T>: forget {}
effect Run<Self_> { tail op go(__self: &Self_) -> Int; }
handler HZ for Run<Z> { tail go(__self: &Z) { 0 } }
canon Run<Z> = HZ;
handler H<A: canon(Run)> for Run<A> { tail go(__self: &A) { 1 } }
canon<T: canon(Run)> Run<W<T>> = H<W<T>>;
fn main() -> Int {
    let x = W<Z> {};
    with h = canon Run<W<Z>> { h.go(&x) }
}
