// corpus.md §5.L.17 A-tracked-queue-join-meet ✅ W-Type
// A queue's element is consumed, so queues from two branches join at the meet of their release lists in either arm order (decision 266): whichever queue `q` is, its continuations release a `B`, so `drain`'s `Queue[Tracked[B], once]` admits it (value `()`).
//~ OUTCOME value ()
struct A: destruct { x: Int } drop { event("a") }
struct B: destruct { x: Int } drop { event("b") }
struct C: destruct { x: Int } drop { event("c") }
fn drain(q: Queue[Tracked[B], once]) -> Unit { drop_empty(q) }
fn main() -> Unit {
    let qa: Queue[Tracked[A, B], once] = queue();
    let qc: Queue[Tracked[B, C], once] = queue();
    let q = if coin() { drop_empty(qc); qa } else { drop_empty(qa); qc };
    drain(q);
    let ra: Queue[Tracked[A, B], once] = queue();
    let rc: Queue[Tracked[B, C], once] = queue();
    let r = if coin() { drop_empty(ra); rc } else { drop_empty(rc); ra };
    drain(r)
}
