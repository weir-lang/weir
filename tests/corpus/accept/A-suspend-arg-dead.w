// corpus.md §5.K.1 A-suspend-arg-dead ✅ R-Migrate A non-portable value read by the suspending statement itself is not in L(p), so a `strict` suspension later in that statement is fine

// A non-portable value read by the suspending statement itself is not live across the suspension (R-Migrate quantifies over L(p)).
//~ OUTCOME value 1
fn wait[io: Io]() -> Int { io.readable(); 0 }
fn main[alloc: Alloc, fr: Free]() -> Int {
    with io = WorkStealing {
        let c = rc[alloc](1);
        let x = { let v = *c; destroy c; v } +% wait[io]();
        x
    }
}
//| fn wait[io: Io]() -> Int { io.readable(); 0 }
//| with io = WorkStealing { let c = rc[alloc](1); let x = { let v = *c; destroy c; v } + wait[io](); x }
