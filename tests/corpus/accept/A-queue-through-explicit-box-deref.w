// corpus.md §5.K.33 A-queue-through-explicit-box-deref ✅ R-Escape: a clause owns a queue it reaches through an explicit `*` of its own `Box`, as through the automatic deref of `b.q`
// (bug: `pure_place`'s `Deref` arm dropped the owner, so `(*b).q` was foreign and pushing or popping the clause's own continuation there was R-ContCapture; a `Box`'s contents are its holder's) Value ().
//~ OUTCOME value ()
effect Park { once op park() -> Unit; }
struct W: destruct { q: Queue[Unit, once] } drop { drop_empty(self.q) }
handler S[alloc: Alloc, fr: Free] for Park {
    once park() cont k {
        let b = new[alloc] W { q: queue() };
        push((*b).q, k);
        let j = pop((*b).q);
        resume j(());
        destroy b
    }
}
fn main[alloc: Alloc, fr: Free]() -> Unit { with s = S[alloc, fr] { s.park(); () } }
