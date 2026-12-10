// corpus.md §5.K.24 A-par-finally-resume-suspend-cause ✅ a `par` branch suspends past itself only through `G`'s resume envelope
// In `G`'s `finally`, a `par` branch resumes `G`'s continuation inside the body of `with h = H(..)`; `H`'s `finally` resumes that body, so its S edge past the branch is the body's, with the body's cause (`G`'s resume envelope admitting S). The branch's R-Par is removable: inference narrows `G`'s resume envelope to `{}` and `G` checks (`G` is never installed). Value 0. (kills `src/check/eff.rs:817:56: replace == with != in Eff::rename`)
//~ OUTCOME value 0
effect E { once op e() -> Unit; }
handler H(mut q: Queue[Unit, once]) for E {
    once e() cont k { push(self.q, k) }
    finally { let k = pop(self.q); resume k(()) on_abort { drop_empty(self.q) }; drop_empty(self.q) }
}
effect P { once op p() -> Unit; }
handler G[th: Threads](s: Slots[Unit, once]) for P shared strict cross {
    once p() cont k { slot_push_ready(self.s, k) }
    finally {
        par[th] i in 0..1 {
            with h = H(queue()) {
                h.e();
                if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { () }
            }
        };
        slot_drop(self.s)
    }
}
fn main() -> Int { 0 }
