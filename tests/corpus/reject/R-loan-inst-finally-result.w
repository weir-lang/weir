// corpus.md §5.S.2 R-loan-inst-finally-result ❌ R-Loan: a function's result borrows `*p` through a `with` whose exit writes `*p` through the state's `&mut` (hole 6580)
// The `with`'s value `&*p` is held while its exit runs, and `finally` writes `*p` through `self.m` (R-Loan clause 15), so the value's loan ends there; it then leaves `f` as its result, which the caller reads after that write. A result holding an ended loan is R-Loan where it leaves. Unchecked it trips frozen-referent, in Kernel W's semantics as in the interpreter (decision 6510).
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { () } finally { *self.m = 9 } }
fn f(p: &mut Int) -> &Int {
    with h = B(&mut *p) { h.bump(); &*p }
}
fn main() -> Int { let n = 0; let w = f(&mut n); *w }
