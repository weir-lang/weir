// corpus.md §5.J R-loan-ref-target-declared-result-write ❌ R-Loan: a shared borrow assigned into an arena's `Ref` target, read back by a callee whose result declares `{h}`, then its lender written while the result lives (decision 11853)
// The result carries the arena's gains, the loan `&n` among them (R-Escape clause 2, R-Store clause 3), so the write to `n` ends it under the live result (R-Loan). Accepted by the tip of the attempt before decision 11853.
//~ ERROR R-Loan @15
//~ UNCHECKED violation frozen-referent
struct M: forget copy { m: &Int }
fn rdd(h: Ref[_] M) -> &{h} Int { h.m }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let n2 = 0;
    let p = arena[al]();
    let h = alloc_ref(p, M { m: &n2 });
    h.m = &n;
    let r = rdd(h);
    n = 7;
    let v = *r;
    destroy p;
    v
}
