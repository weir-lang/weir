// corpus.md §5.S.2 R-loan-inst-reborrow-result ❌ R-Loan: R-loan-inst-finally-result with `p` reborrowed first, so the state's `&mut *p` refines the loan `p` holds (hole 6580, found by mutation)
// `p = &mut *p` makes `p` hold a loan; the field `&mut *p` and the result `&*p` both refine it. The exit's `finally` writes `*p`, but the result's loan was kept as one taken through the state, since its `via` met that outer loan, which the instance reaches through its field: only the state's own loans make a borrow the receiver's (`instance_ends_loans`). Found by `just mutate-set` seed 1, mutant 37490 (write-insert) of R-loan-inst-finally-result, through frozen-referent. Unchecked it trips frozen-referent, in Kernel W's semantics as in the interpreter (decision 6510).
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { () } finally { *self.m = 9 } }
fn f(p: &mut Int) -> &Int {
    p = &mut *p;
    with h = B(&mut *p) { h.bump(); &*p }
}
fn main() -> Int { let n = 0; let w = f(&mut n); *w }
