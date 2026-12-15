// corpus.md §5.S.2 R-handle-mut-frozen-state-op-results-rc-state-read-first ❌ R-HandOut, W-Type: R-frozen-state-op-results-rc-state's former neighbour, `***p` read before `w = h.get()` is taken and written, which nothing observes: rejected all the same
// Formerly A-frozen-state-op-results-rc-state-read-first, value 1, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1); no `&mut` is made into storage an `Rc` or `Ref` reaches (K2); that storage is written by assignment or a built-in, whether or not anything uses the target afterwards.
//~ ERROR R-HandOut @10
//~ ERROR W-Type @11
effect Rd {
    tail op peek() -> &Rc[heap] &mut Int;
    tail op get() -> &mut Int;
}
handler S[fr: Free[heap]](mut m: Rc[heap] &mut Int) for Rd {
    tail peek() { &self.m }
    tail get() { &mut **self.m }
    finally { let b = self.m; destroy[fr] b }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let x = 1;
    with h = S[fr](rc[al](&mut x)) {
        let p = h.peek();
        let v = ***p;
        let w = h.get();
        *w = 5;
        v
    }
}
