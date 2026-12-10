// corpus.md §5.L.3 A-loop-migrate-dead ✅ R-Migrate

// `c` is read before the loop only, so it is dead at the body's suspension (`unwind "done"`). `c` is read before the loop only: the body never names it, so it is dead at the body's suspension.
//~ OUTCOME unwind "done"
fn main[t: Throw, al: Alloc, fr: Free]() -> Unit {
    with io = WorkStealing {
        let c = rc[al](1);
        let v = *c;
        destroy c;
        loop { io.readable(); t.throw("done") }
    }
}
