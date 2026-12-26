// corpus.md §5.K.208 R-reentry-by-a-callback-that-the-clause-hands-on ❌ R-NoReentry, R-Loan: `park` runs the callback inside its own instance's clause, by what it resumes, and the callback performs on `p` again; the loan of `p`'s state is broken by the same call (R-Loan)
// Found by breaking the self-hosted check: with a mutant of `taken` (envelope.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Loan @17
//~ ERROR R-NoReentry @17
//~ UNCHECKED outcome
effect Park { once op park(g: fn() -> Unit) -> Unit; tail op armed() -> Bool; once op stop() -> Unit; }
struct L: linear { v: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
handler H[t: Throw](mut q: Queue[Unit, once], mut ready: Bool) for Park {
    once park(g: fn() -> Unit) cont k { push(self.q, k); let l = L { v: 1 }; discard l; let j = pop(self.q); resume j(()) }
    tail armed() { self.ready }
    once stop() cont k { cancel k; t.throw("stop") }
    finally { drop_empty(self.q) }
}
fn main() -> Unit {
    with c = Catch {
        with p = H[c](queue(), false) { p.park(|| -> Unit { if p.armed() { p.stop() } else {}; }); }
    }
}
