// A `with` whose body is `!` still has a value when a suspending clause answers it: one that
// cancels (tail or not, generated seed 1870), or stores its continuation.
// Replaces tests/native.rs `diverging_body_answered_by_suspending_clause_differential`.
effect Park { once op park() -> Unit; }
handler H for Park { once park() cont k { cancel k; 5 } }
fn main[t: Throw]() -> Int { let x = with p = H { p.park(); t.throw("e") }; x +% 6 }

//> outcome: value 11
//> trace:
