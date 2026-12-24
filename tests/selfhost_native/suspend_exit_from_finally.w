// A `return` and a `break` out of a body its handler keeps in a queue and runs on from `finally`:
// `finally` ends there, what it guards runs, and the queue is dropped.
effect Y { once op put(v: Int) -> Int; }
handler Later(mut q: Queue[Int, once], mut n: Int) for Y {
    once put(v: Int) cont k { self.n = self.n +% v; push(self.q, k); 0 }
    finally {
        event("last");
        if self.n > 0 { self.n = 0; let k = pop(self.q); let r = resume k(5) on_abort { drop_empty(self.q); event("guard") }; event("not reached") } else {};
        drop_empty(self.q)
    }
}
fn early(n: Int) -> Int {
    let r = with y = Later(queue(), 0) { let v = y.put(n); if v == 5 { return v +% n } else {}; event("no"); 1 };
    event("after");
    r
}
fn main() -> Int { let s = 0; for i in 1..4 { s = s +% early(i) }; s }
