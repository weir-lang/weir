// corpus.md §5.K.17 R-bound-glue-cycle ❌ R-Bound

// The same (as R-bound-handler-cycle) for drop glue: `struct W: destruct { n: Int } drop[c: Q] { c.q(); g(self.n - 1) }`, where `g` destroys a `W` with a `once` `Q` (R-Bound at the `destroy`). `glue_summary`'s `self.mute == 0` → `!=` survives it: the `destroy` also checks a glue instance for the supplied signatures, whose summary `g` assumes, so `g` is checked again all the same.
//~ ERROR R-Bound @8
effect Q { once op q() -> Unit; }
handler Once for Q { once q() cont k { resume k(()) } }
struct W: destruct { n: Int } drop[c: Q] { c.q(); g(self.n -% 1) }
fn g(n: Int) -> Unit { if n > 0 { with x = Once { let w = W { n: n }; destroy[x] w } } else { () } }
fn main() -> Unit { g(2) }
