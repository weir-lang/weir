// corpus.md §5.L.3 R-loop-migrate ❌ R-Migrate

// `c` is read at the start of the body, so it is live at the suspension later in the body: the next iteration reads it on the other thread (migration monitor).
//~ ERROR R-Migrate @9
//~ UNCHECKED violation migration
fn main[alloc: Alloc, fr: Free]() -> Int {
    with io = WorkStealing {
        let c = rc[alloc](1);
        loop { let x = *c; event("tick"); io.readable() on_abort { destroy c }; }
    }
}
//| with io = WorkStealing { let c = rc[alloc](1); loop { let x = *c; event("tick"); io.readable() on_abort { destroy c }; } }
