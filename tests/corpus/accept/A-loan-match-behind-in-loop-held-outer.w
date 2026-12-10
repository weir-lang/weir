// corpus.md §5.S.4 A-loan-match-behind-in-loop-held-outer ✅ value 5: in a clause, a `loop` body's `match &self.e` binds `k`, an `&mut` held in the handler's state, and stores `&**k` into `rk`, declared before the loop and read after it (decision 7338)
// A shared borrow of handler state that holds an `&mut` also takes the shared loan of what that `&mut` points to (`behind_loan`, R-Loan clause 17), for a `match` by borrow at its scrutinee (`LoanAt::Behind`). `loan_nodes` makes that node before the loop, so the back edge carries it: made in the iteration, `rk` would hold a node of the iteration (R-Escape: "`rk` holds a borrow of `&self.e`, which ends with this loop iteration").
//~ OUTCOME value 5
enum E: forget { One(&mut Int), Two }
effect Get { tail op get() -> Int; }
handler H(e: E) for Get {
    tail get() {
        let z = 7;
        let rk = &z;
        let j = 0u32;
        loop { if j < 2u32 { match &self.e { One(k) => { rk = &**k }, Two => () }; j = add_proved(j, 1u32) } else { break } };
        *rk
    }
}
fn main() -> Int { let n = 5; with h = H(One(&mut n)) { h.get() } }
