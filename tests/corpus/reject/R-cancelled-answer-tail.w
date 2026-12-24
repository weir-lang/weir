// corpus.md §5.D.1 R-cancelled-answer-tail ❌ W-Type (R-Clause clause 13): a clause that cancels the body and then resumes, in tail position, the continuation its cleanup left gives the `with` what the unwind gives, which is no `Int`
// `named` binds the other continuation under the clause's own `k`, `caught` cancels in a guard whose abort the clause catches, `returned` resumes in a `return`.
//~ ERROR W-Type @27
//~ ERROR W-Type @28
//~ ERROR W-Type @29
//~ UNCHECKED ill-formed
effect E { once op a() -> Unit; linear op b() -> Unit; }
effect X { raise op x() -> !; }
handler HX for X { raise x() { () } }
handler Named[al: Alloc](mut q: Queue[Unit, linear]) for E {
    once a() cont k { cancel k; let k = pop(self.q); resume k(()) }
    linear b() cont k { push(self.q, k); new[al] (6) }
    finally { drop_empty(self.q) }
}
handler Caught[al: Alloc](mut q: Queue[Unit, linear]) for E {
    once a() cont k { with x = HX { let z = x.x() on_abort { cancel k }; () }; let j = pop(self.q); resume j(()) }
    linear b() cont k { push(self.q, k); new[al] (6) }
    finally { drop_empty(self.q) }
}
handler Returned[al: Alloc](mut q: Queue[Unit, linear]) for E {
    once a() cont k { cancel k; let j = pop(self.q); return resume j(()) }
    linear b() cont k { push(self.q, k); new[al] (6) }
    finally { drop_empty(self.q) }
}
fn read[al: Alloc](b: Box[_] Int) -> Int { let v = *b; destroy[al] b; v }
fn main[al: Alloc]() -> Int {
    let a = with h = Named[al](queue()) { h.a() on_abort { h.b() }; new[al] (9) };
    let b = with h = Caught[al](queue()) { h.a() on_abort { h.b() }; new[al] (9) };
    let c = with h = Returned[al](queue()) { h.a() on_abort { h.b() }; new[al] (9) };
    read[al](a) +% read[al](b) +% read[al](c)
}
