// corpus.md §5.D.1 A-cancelled-answer-tail-other ✅ R-cancelled-answer-tail's neighbour: a tail `resume` of the clause's own continuation, or of another in a clause that cancels none, answers to the `cancel` unwinding the body, so the `with` may have any answer type
//~ OUTCOME value 15
effect E { once op a(go: Int) -> Int; linear op b() -> Unit; linear op c() -> Unit; }
handler H[al: Alloc](mut q: Queue[Unit, linear]) for E {
    once a(go: Int) cont k { if go < 1 { cancel k; 5 } else { resume k(go) } }
    linear b() cont k { push(self.q, k); let j = pop(self.q); resume j(()) }
    linear c() cont k { resume k(()) }
    finally { drop_empty(self.q) }
}
fn main[al: Alloc]() -> Int {
    with h = H[al](queue()) { let n = h.a(1); h.b(); n +% h.a(0) on_abort { h.b(); h.c() } }
        +% with h = H[al](queue()) { h.a(4) +% h.a(6) on_abort { h.b(); h.c() } }
}
