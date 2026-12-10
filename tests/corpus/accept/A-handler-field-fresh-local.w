// corpus.md §5.S A-handler-field-fresh-local ✅ `Sched(q)` with `let q: Queue[Unit, once] = queue()` and nothing pushed

// a queue field may start from a local that is still fresh (R-ContCapture, Owners; decision 145). Value 0.
//~ OUTCOME value 0
effect Park { once op park() -> Unit; }
handler Sched(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main() -> Int { let q: Queue[Unit, once] = queue(); with p = Sched(q) { p.park() }; 0 }
