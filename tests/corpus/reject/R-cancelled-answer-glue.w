// corpus.md §5.D.1 R-cancelled-answer-glue ❌ W-Type (R-Clause clause 13): the cleanup of a cancelled body is also the drop glue its guards run
// The clause of `a` cancels its own body and resumes the glue its cleanup suspended in; natively the `Box` it returned was never written.
//~ ERROR W-Type @13
//~ UNCHECKED ill-formed
effect E { once op a() -> Unit; linear op b() -> Unit; }
struct B: destruct { n: Int } drop[e: E] { e.b() }
handler H[al: Alloc](mut q: Queue[Unit, linear]) for E {
    once a() cont k { cancel k; let j = pop(self.q); let z: Box[_] Int = resume j(()); z }
    linear b() cont k { push(self.q, k); new[al] (6) }
    finally { drop_empty(self.q) }
}
fn main[al: Alloc]() -> Int {
    let r = with h = H[al](queue()) { let b = B { n: 1 }; h.a() on_abort { destroy[h] b }; destroy[h] b; new[al] (9) };
    let v = *r;
    destroy[al] r;
    v
}
