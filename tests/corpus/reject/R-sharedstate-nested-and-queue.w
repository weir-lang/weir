// corpus.md §5.K.45 R-sharedstate-nested-and-queue ❌ R-SharedState: a write under a field (`self.a.x`, `*self.p`) or a `push`/`pop` on a queue field writes that field, which the handler must declare `mut`
// `plain_writes` takes the field a place under `self` starts with, and counts `push`/`pop` on a queue rooted at `self` (R-SharedState clauses 1–2, decision 647). Static only.
//~ ERROR R-SharedState @9
//~ ERROR R-SharedState @10
//~ ERROR R-SharedState @11
struct A: forget copy { x: Int }
effect E { tail op f() -> Unit; once op g() -> Unit; }
handler H(a: A, p: &mut Int, q: Queue[Unit, once]) for E {
    tail f() { self.a.x = 1; }
    once g() cont k { *self.p = 2; push(self.q, k) }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main() -> Int { let n = 0; with h = H(A { x: 0 }, &mut n, queue()) { h.f(); h.g() }; 0 }
