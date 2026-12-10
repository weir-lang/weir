// corpus.md §5.R.2 A-par-pinned-resume-clause ✅ R-Par clause 2: a `par` executor whose clause keeps a non-portable value across its own `resume`
// Decision 2980. R-Par asks the handler's token to be portable (R-ShareCap clause 1) but for a pinned `resume`: a clause a task enters runs on the thread running the task, and its `resume` returns there, so `a` never changes threads. Here the body performs `hop` before any suspension; a task performing it after one would hold `e` across a `strict` suspension, which R-Migrate rejects for a pinned token. Value 0 on every path.
//~ EVERY value 0
struct A: forget affine { v: Int }
effect E { once op wait() -> Unit; once op hop() -> Int; }
handler H[th: Threads, al: Alloc](s: Slots[Unit, once]) for E shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    once hop() cont k { let a = A { v: 1 }; resume k(2); let y = a.v; () }
    finally {
        par[th] i in 0..2 {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else { () }
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with e = H[th, al](slots[al]()) { let x = e.hop(); () };
    0
}
