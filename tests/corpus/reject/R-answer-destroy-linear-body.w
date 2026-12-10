// corpus.md §5.K.50 R-answer-destroy-linear-body ❌ R-Bound: a clause that destroys the `with`'s value narrows the answer bound to a type that is not linear, which the linear body type does not satisfy
// (kills `src/check/index.rs:902:13: delete match arm Ty::Answer(k) in Index<'p>::destr_in`) `destroy r` of a possibly linear `R` is R-Linear at the clause, which inference discharges by narrowing the bound (R-answer-discard-abstract). Unchecked, the clause destroys the linear `L` (linear monitor).
//~ ERROR R-Bound @9
//~ UNCHECKED violation linear
struct L: linear {}
fn finish(t: L) -> Unit { discard t }
effect P { once op a() -> Unit; }
handler Done[f: Fatal, al: Alloc] for P { once a() cont k { let r = resume k(()); destroy r; f.fatal("done") } }
fn main[f: Fatal, al: Alloc]() -> Unit { let l = with h = Done[f, al] { h.a(); L {} }; finish(l) }
