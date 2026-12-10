// corpus.md §5.K.17 A-migrate-root-free-later ✅ A box made after a suspension on `WorkStealing` and freed through the root's portable `Free`

// a portable token is never left behind (decision 127). Value 1. (kills `src/check/edges.rs:1088:39: replace || with && in Checker<'p>::leave_behind`) A box made after a migration is freed through the root's portable `Free`, which is never left behind. (kills leave_behind's `||`)
//~ OUTCOME value 1
struct P: forget { x: Int }
fn main[a: Alloc, f: Free]() -> Int {
    with io = WorkStealing { io.readable() };
    let b = new[a] P { x: 1 };
    let m = b.x;
    destroy b;
    m
}
