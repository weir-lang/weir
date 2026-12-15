// corpus.md §5.S.2 R-handle-mut-frozen-state-op-results-shared-receiver-int-field ❌ R-HandOut, W-Type, R-Loan, R-SharedState: under a `shared` receiver whose state `P { a: &mut x, n: 2 }` holds an `&mut` beside an `Int`, `p = h.peekn()` (`&self.m.n`) is live while `w = h.get()` (`&mut *self.m.a`) writes `x`, then `*p` read, which nothing observes: rejected all the same
// Formerly A-frozen-state-op-results-shared-receiver-int-field, value 2, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
// Decision 7805: `p` borrows the state, and its loan refines the exclusive loan the state holds (`result_loan`), which the write through `w` ends: `*p` is R-Loan too. The declarations cannot tell `&self.m.n` from `&*self.m.a` (invariant 6).
//~ ERROR R-HandOut @15
//~ ERROR R-SharedState @15
//~ ERROR R-HandOut @16
//~ ERROR W-Type @16
//~ ERROR R-Loan @24
struct P: forget { a: &mut Int, n: Int }
effect Rd {
    tail op peekn() -> &Int;
    tail op get() -> &mut Int;
}
handler S(mut m: P) for Rd shared {
    tail peekn() { &self.m.n }
    tail get() { &mut *self.m.a }
}
fn main() -> Int {
    let x = 1;
    with h = S(P { a: &mut x, n: 2 }) {
        let p = h.peekn();
        let w = h.get();
        *w = 5;
        *p
    }
}
