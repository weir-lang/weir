// corpus.md §5.S.2 R-frozen-state-borrow-ordered-against-entry ❌ R-HandOut, R-Par, W-Type, R-Loan: two `par` branches share a handler instance `h`; branch 0 takes `p = h.peek()`, `&*self.r` made in the clause, while branch 1 enters `tick` and then writes `x` through `w = h.get()`; after the join, `*p` reads
// Unchecked, `p` freezes `x` until a clause of `h` is entered after its making (decision 7105): on the path where branch 1 enters `tick`, branch 0 then makes `p` and branch 1 writes, `*p` is frozen-referent; where `p` is made first, `tick` ends its freeze. The two branches' transitions share no other resource, so only the read of `h`'s entry stamp that `access_in` records for a borrow made through `h`'s state (`Tracked::note_read`) keeps sleep sets from taking them as commuting and pruning the path that fires (the harness explores a reject case with and without them, `reduction_agrees`). Kills `replace != with == in M::access_in` on its `inst != NO_INST`, and at the landing `src/interp/place.rs:680:18: replace match guard inst != NO_INST with false` (decision 7259): sleep sets miss the violation.
// Decision 7805: `w` borrows `h`'s state exclusively, so `h.tick()` while it lives is R-Loan too (clause 1). Unchecked since decision 7840, `*w = 5` after `h.tick()` is receiver-loan on every path (`w`, a writing borrow made through the `shared` instance's state, used after another of its clauses was entered), so the ordering this case was written for is R-frozen-state-borrow-ordered-against-entry-outside-mut's.
//~ ERROR R-HandOut @13
//~ ERROR W-Type @13
//~ ERROR R-Par @20
//~ ERROR R-Par @22
//~ ERROR R-Loan @25
//~ ERROR R-Par @25
//~ ERROR R-Par @27
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op get() -> &mut Int; tail op tick() -> Unit; }
handler S(mut r: &mut Int) for Rd shared cross { tail peek() { &*self.r } tail get() { &mut *self.r } tail tick() { } }
fn main[th: Threads]() -> Int {
    let x = 1;
    let y = 0;
    with h = S(&mut x) {
        let w = h.get();
        let p = &y;
        par[th] i in 0..2 {
            if i == 0 {
                p = h.peek()
            } else {
                let a = atomic(0);
                h.tick();
                let o = atomic_load(&a, SeqCst);
                *w = 5
            }
        };
        *p
    }
}
