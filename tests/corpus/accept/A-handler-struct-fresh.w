// corpus.md §5.K.11 A-handler-struct-fresh ✅ `Sched(S { q: queue(), n: 1 })`

// a struct literal starts empty when every field that may hold a continuation does; `n` is not checked. A handler field whose struct type holds a queue starts empty when the literal's queue field is `queue()`; its `n` field needs no such check (R-ContCapture: a handler field that may hold a continuation starts fresh).
//~ OUTCOME value 0
effect Park { once op park() -> Unit; }
struct S: destruct { q: Queue[Unit, once], n: Int } drop { drop_empty(self.q) }
handler Sched(mut s: S) for Park {
    once park() cont k { push(self.s.q, k) }
    finally { let k = pop(self.s.q); resume k(()); let s = self.s; destroy s }
}
fn main() -> Int {
    with p = Sched(S { q: queue(), n: 1 }) { p.park() };
    0
}
