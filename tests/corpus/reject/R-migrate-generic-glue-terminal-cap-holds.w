// corpus.md §5.O.5 R-migrate-generic-glue-terminal-cap-holds ❌ R-Migrate: R-migrate-generic-glue-callee-holds where `T`'s `drops` bound names a capability declared `migrates` of an effect with only a `terminal` op: its view admits glue that moves the task, so `destroy t` is a migration point with `r` held. Static only
// Decision 2600 (kills `Unseen::run`'s `c.sig.migrates || c.sig.migrates_inline(None)` mutated to `&&`, decision 2420): `m` has no S edge and no inline migration, so the point's entry of `m` (`enter_cap`) moves nothing, and only the view's `migrates` makes the destroy move the task; the mutant accepted `f`. Where `m` has an S edge (A-migrate-generic-glue-drops-cap's `Hop`) or migrates inline, its entry already moves the task, which is why no earlier case told the two apart. No handler of a `terminal`-only effect migrates, so no call could supply one: `main` calls nothing.
//~ ERROR R-Migrate @7
effect Rz { terminal op stop() -> !; }
pub fn f<T: portable drops {m}>[m: Rz portable migrates, al: Alloc {alloc: tail} portable](t: T) -> Int {
    let r = rc[al](1);
    destroy t;
    let v = *r; destroy r; v
}
fn main() -> Int { 0 }
