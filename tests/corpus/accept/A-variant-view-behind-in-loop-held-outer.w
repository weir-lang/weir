// corpus.md §5.S.4 A-variant-view-behind-in-loop-held-outer ✅ value 5: in a clause, a variant loop's view `match &self.e { [v](p) => … }` of state holding an `&mut` stores `p` into `rk`, declared before the loop and read after it (decision 11010)
// A-loan-match-behind-in-loop-held-outer's variant-view twin. The view takes its scrutinee's loans as a plain `match &self.e` does, the shared loan and the loan of what the state's `&mut` points to (`behind_loan`, R-Loan clause 17), and `loan_nodes` makes them before the variant loop, so the back edge carries them: made in the iteration, `rk` would hold a node of the iteration (R-Escape: "`rk` holds a borrow of `&self.e`, which ends with this loop iteration"). (kills `delete match arm ExprKind::VariantMatch{…} | ExprKind::ReflectMatch{…} in Checker<'_>::loan_nodes`)
//~ OUTCOME value 5
enum E: forget { One(&mut Int), Two }
effect Get { tail op get() -> Int; }
handler H(e: E) for Get {
    tail get() {
        let o = Two;
        let rk = &o;
        comptime for v in variants<E>() {
            match &self.e {
                [v](p) => { rk = p },
                _ => (),
            }
        };
        match &*rk { One(k) => **k, Two => 0 }
    }
}
fn main() -> Int { let n = 5; with h = H(One(&mut n)) { h.get() } }
