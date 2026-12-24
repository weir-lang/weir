// corpus.md §5.D.1 R-cancelled-answer-tail-int ❌ W-Type (R-Clause clause 13): R-cancelled-answer-tail inside Kernel W, with an `Int` answer
//~ ERROR W-Type @10
effect E { once op a() -> Unit; linear op b() -> Unit; }
handler H[al: Alloc](mut q: Queue[Unit, linear]) for E {
    once a() cont k { cancel k; let j = pop(self.q); resume j(()) }
    linear b() cont k { push(self.q, k); 6 }
    finally { drop_empty(self.q) }
}
fn main[al: Alloc]() -> Int {
    with h = H[al](queue()) { h.a() on_abort { h.b() }; 9 }
}
