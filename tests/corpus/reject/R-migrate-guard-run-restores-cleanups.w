// corpus.md §5.K.59 R-migrate-guard-run-restores-cleanups ❌ R-Migrate: a `with` whose `finally` reads a non-portable field, inside the guarded expression, migrates after an abort point that ran the guard
// The guard runs at `g[t](2)`; the `WorkStealing` suspension after it moves the task, and `H`'s pending `finally` reads `self.c: Rc[heap] Int` on the new thread (R-Migrate). Unchecked, the migration monitor fires. (kills `delete ctx.cleanups.extend(cleanups); [stmt.delete_call]`)
//~ ERROR R-Migrate @8
effect T { tail op t() -> Int; }
handler H[fr: Free[heap]](c: Rc[heap] Int, n: Int) for T shared { tail t() { self.n } finally { let c = self.c; destroy c } }
fn g[t: Throw](n: Int) -> Int { if n < 0 { t.throw("neg") } else { n } }
fn main[al: Alloc, fr: Free[heap], t: Throw]() -> Int {
    { with h = H[fr](rc[al](1), 2) { g[t](2); with io = WorkStealing { io.readable() }; 0 } } on_abort { () }
}
