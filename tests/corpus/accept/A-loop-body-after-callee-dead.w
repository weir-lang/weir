// corpus.md §5.K.24 A-loop-body-after-callee-dead ✅ A local closure called just before a `loop` is dead at the body's suspension
// `f(); loop { io.readable(); break };`: the call names `f` at the position just before the loop body's first, which is not in the body's live range, so `f` (borrowing non-portable `c`) is not held across `io.readable()` (kills `src/check/live.rs:324:40: replace + with * in Walk::expr`). Value 2.
//~ OUTCOME value 2
fn main[al: Alloc, fr: Free]() -> Int {
    with io = WorkStealing {
        let c = rc[al](1);
        let f = || -> Int { *c };
        f();
        destroy c;
        loop { io.readable(); break };
        2
    }
}
