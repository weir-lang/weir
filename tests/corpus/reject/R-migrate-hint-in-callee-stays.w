// corpus.md §5.L.5 R-migrate-hint-in-callee-stays ❌ R-Migrate, W-Move: a `migrate()` in a function a `strict` clause calls is no hint: only one the clause itself makes moves its continuation (decision 13640)

// `M`'s `park` calls `hint()`, whose `migrate()` the interpreter ignores (the hint is the clause's own, `K::Call` stops the search for it), so `r`, held across `ex.park()` (R-Migrate: the checker assumes any `strict` S edge may move), stays on its thread and the unchecked run's first violation is the read of `r` after its `destroy` (W-Move), not a migration. (kills `src/interp/builtin.rs:324:25: delete match arm K::Call{..} in M<'a, 'p, 't>::builtin_done`, decision 13676)
//~ ERROR R-Migrate @21
//~ ERROR W-Move @24
//~ ERROR W-Move @15
//~ UNCHECKED violation object-liveness
effect Ex { once op park() -> Unit; }
fn hint() -> Unit { migrate() }
handler M(mut q: Queue[Unit, once]) for Ex shared strict {
    once park() cont k { hint(); push(self.q, k) }
    finally {
        let k = pop(self.q);
        drop_empty(self.q);
        resume k(())
    }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let r = rc[al](1);
    with ex = M(queue()) {
        ex.park() on_abort { destroy[fr] r };
        let v = *r;
        destroy[fr] r;
        let w = *r;
        ()
    };
    0
}
