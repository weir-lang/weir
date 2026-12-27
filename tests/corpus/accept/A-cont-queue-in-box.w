// corpus.md §5.K.207 A-cont-queue-in-box ✅ a clause pushes its continuation into a queue in a box of its own, and pops it there
// What a box owns is its holder's, with the `*` written or not. (decision 16729).
//~ OUTCOME value ()
effect Park { once op park() -> Unit; }
struct W: destruct { q: Queue[Unit, once] } drop { drop_empty(self.q) }
handler S[al: Alloc, fr: Free] for Park {
    once park() cont k { let b = new[al] W { q: queue() }; push(b.q, k); let j = pop(b.q); resume j(()); destroy b }
}
fn main[al: Alloc, fr: Free]() -> Unit { with s = S[al, fr] { s.park() } }
