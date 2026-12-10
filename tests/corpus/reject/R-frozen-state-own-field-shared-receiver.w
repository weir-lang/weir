// corpus.md §5.S.2 R-frozen-state-own-field-shared-receiver ❌ R-Loan, R-SharedState: R-frozen-state-own-field-written-in-clause under a `shared` receiver
// A clause of a `shared` handler borrows no `mut` field (R-SharedState clause 8), so what a clause's borrow of its state reaches no other clause writes: the borrow is `Fresh::Own` as an exclusive instance's is, and the write of `self.x` under `p` is seen at the read (backlog L23 item 18). Only a borrow a `finally` makes stays unfrozen (`Fresh::Yes`, R-frozen-state-shared-finally-own-field); before, every borrow of a `shared` instance's state was, and the unchecked run read the 5 written (decision 7842).
//~ ERROR R-SharedState @9
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect E { tail op go() -> Int; }
handler H(mut x: Int) for E shared {
    tail go() {
        let p = &self.x;
        self.x = 5;
        *p
    }
}
fn main() -> Int { with h = H(1) { h.go() } }
