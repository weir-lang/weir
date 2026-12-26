// corpus.md §5.K.208 A-migrate-a-finalizer-that-waits-over-a-borrow-it-never-reads ✅ `G` borrows a field of an affine value of the caller's and its finalizer waits; nothing past the wait uses either
// Found by breaking the self-hosted check: with a mutant of `state` (moves.weir) it told otherwise, and no other case showed it.
//~ OUTCOME value ()
struct A: forget affine { v: Int }
effect X { tail op x() -> Unit; }
handler G[mv: Io](r: &Int) for X shared {
    tail x() {}
    finally {
        mv.readable();
    }
}
fn main() -> Unit {
    with mv = WorkStealing {
        let a = A { v: 1 };
        with g = G[mv](&a.v) {}
    }
}
