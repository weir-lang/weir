// corpus.md §5.K.208 A-migrate-an-allocator-with-state-around-a-wait ✅ `Count` has state of its own and is held across the wait; no clause of it is entered while the task may move
// Found by breaking the self-hosted check: with a mutant of `nesting` (moves.weir) it told otherwise, and no other case showed it.
//~ OUTCOME value 0
handler Count[up: Alloc](mut n: Int) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) {}
}
fn hop[mv: Io]() -> Unit { mv.readable() }
effect Yield { once op yield_(v: Int) -> Unit; }
handler Twice[al: Alloc](mut n: Int) for Yield {
    once yield_(v: Int) cont k { resume k(()); }
}
fn main[al: Alloc]() -> Int { with mv = WorkStealing {
    with c = Count[al](0) {
        with s = Twice[c](0) {
            hop[mv]()
        }
    };
    0
} }
