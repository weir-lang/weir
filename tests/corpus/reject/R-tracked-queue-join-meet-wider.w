// corpus.md §5.L.17 R-tracked-queue-join-meet-wider ❌ W-Type
// The join of two queues is the meet of their release lists, not more (decision 266): `q` may be `qc`, whose continuations release a `C` but not an `A`, so it is a `Queue[Tracked[B], once]` and `drain` may not resume it with an `A`-holding owner.
//~ ERROR W-Type @12
struct A: destruct { x: Int } drop { event("a") }
struct B: destruct { x: Int } drop { event("b") }
struct C: destruct { x: Int } drop { event("c") }
fn drain(q: Queue[Tracked[A, B], once]) -> Unit { drop_empty(q) }
fn main() -> Unit {
    let qa: Queue[Tracked[A, B], once] = queue();
    let qc: Queue[Tracked[B, C], once] = queue();
    let q = if coin() { drop_empty(qc); qa } else { drop_empty(qa); qc };
    drain(q)
}
