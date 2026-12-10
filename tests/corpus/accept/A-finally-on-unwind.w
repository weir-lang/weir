// corpus.md §5.K.5 A-finally-on-unwind ✅ R-With

// An outer throw crossing `Holder` runs its `finally` as cleanup (trace `fin, caught`).
//~ OUTCOME value ()
//~ TRACE fin, caught
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Nop { tail op nop() -> Unit; }
handler Holder(q: Queue[Unit, once]) for Nop {
    tail nop() { () }
    finally { event("fin"); drop_empty(self.q) }
}
fn go[t: Throw](n: Int) -> Unit { if n == 1 { t.throw("x") } else { () } }
fn main() -> Unit { with t = Catch { with h = Holder(queue()) { go[t](1); () } } }
//| with t = Catch { with h = Holder(queue()) { go[t](1); () } }
