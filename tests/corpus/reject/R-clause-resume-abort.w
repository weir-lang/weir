// corpus.md §5.K.6 R-clause-resume-abort ❌ R-Edge; Core W reports R-Bound

// In a clause, `resume` takes the body's A edges; the clause's queue is live across it (linear monitor). Core W reports R-Bound (decision 125): the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds. The resumed body throws through the clause frame while the clause's queue `q` is live.
//~ ERROR R-Bound @10
//~ UNCHECKED violation linear
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Park { once op park() -> Unit; }
handler P[al: Alloc] for Park { once park() cont k { let q: Queue[Unit, once] = queue(); resume k(()); drop_empty(q) } }
fn go[t: Throw](n: Int) -> Unit { if n == 1 { t.throw("x") } else { () } }
fn main[al: Alloc]() -> Unit { with t = Catch { with p = P[al] { p.park(); go[t](1) } } }
//| once park() cont k { let q: Queue[Unit, once] = queue(); resume k(()); drop_empty(q) }
