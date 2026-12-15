// corpus.md §5.S.2 R-state-lend-outside-mut-write-under-result ❌ R-HandOut, R-Loan: the instance is built from an existing `r = &mut n` (`HI(r)`), `p = a.peek()`, then `*r = 5` writes under `p`
// Found by the StateKernel hunt (c47i): with decision 7805's first form the result held `a.state` and no loan of its own, and the write through `r` ended nothing it held. A result borrowing the state also refines the exclusive loans its state holds (`result_loan`), so the write through `r`, which holds that loan, ends it.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HI(mut h: &mut Int) for Pk2 { tail peek() { &*self.h } }
fn main() -> Int { let n = 1; let r = &mut n; with a = HI(r) { let p = a.peek(); *r = 5; *p } }
