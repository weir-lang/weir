// corpus.md §5.K.14 A-kernel-field-glue-self-borrow-before-move ✅ Drop glue borrows `self` whole while every field is there, then moves its linear field out and consumes it
// Inside Kernel W since S6 R3 (decision 2260): glue's `self` is a place of the struct it destroys, whose fields are pseudo-locals (`own_self_fields`). `&self` whole needs every field still owned (`place_walk`), which holds before `let s = self.s`; the borrow `r` is dead by then. The neighbour R-kernel-field-glue-self-after-move moves first. Output `p`, value 0.
// --- shared setup ---
struct S: linear {}
struct P: destruct { s: S, d: Int } drop {
    let r = &self;
    let n = (*r).d;
    let s = self.s;
    discard s;
    event("p")
}
fn main() -> Int {
    let p = P { s: S {}, d: 2 };
    destroy p;
    0
}
