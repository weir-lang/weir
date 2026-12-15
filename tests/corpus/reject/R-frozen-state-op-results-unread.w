// corpus.md §5.S.2 R-frozen-state-op-results-unread ❌ R-HandOut, R-Loan: R-frozen-state-op-results-written-between with `p` never read after the write: `w = h.get()`, `p = h.peek()`, `*w = 5`
// Pins the rule's choice, not a monitor's: no read through `p` follows the write, so the unchecked run is quiet and this case has no UNCHECKED line. Taking the shared result `p` ends `w`'s exclusive loan where it is taken (R-Loan clause 14, T1), as `let w = &mut x; let p = &x; *w = 5` and `&self.m` beside `&mut *self.m` in a clause are refused: a result that borrows is a borrow (decision 7354). The clause-15-only alternative, which ends nothing at the taking and lets the write end `p`'s loan, would accept this program (decision 7355).
// Decision 7805: the report moves from the write to `h.peek()`, a use of `h` while `w`, a borrow of its state, lives (R-Loan clause 1); the taking's T1 through `state_behind` (clause 21) is gone. The rule's choice stays pinned: the program is refused with no read after the write.
//~ ERROR R-HandOut @12
//~ ERROR R-HandOut @13
//~ ERROR R-Loan @19
effect Rd {
    tail op peek() -> &&mut Int;
    tail op get() -> &mut Int;
}
handler S(mut m: &mut Int) for Rd {
    tail peek() { &self.m }
    tail get() { &mut *self.m }
}
fn main() -> Int {
    let x = 1;
    with h = S(&mut x) {
        let w = h.get();
        let p = h.peek();
        *w = 5;
        0
    }
}
