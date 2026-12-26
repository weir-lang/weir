// A `with` whose body is `!` still has a value when a suspending clause answers it: one that
// cancels (tail or not, generated seed 1870), or stores its continuation.
// Replaces tests/native.rs `diverging_body_answered_by_suspending_clause_differential`.
effect Park { once op park() -> Unit; }
handler Q(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k); 4 }
    finally { let k = pop(self.q); cancel k; drop_empty(self.q) }
}
fn main[t: Throw]() -> Int { let x = with p = Q(queue()) { p.park(); t.throw("e") }; x +% 6 }

//> outcome: value 10
//> trace:
