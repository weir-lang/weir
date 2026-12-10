// corpus.md §5.S.2 A-frozen-state-shared-clause-other-field ✅ value 6: a `shared` handler's clause borrows a field not declared `mut`, writes its `mut` field and reads the borrow
// What a clause's borrow of a `shared` instance's state reaches no clause writes (R-SharedState clause 8): the borrow is `Fresh::Own` and freezes the state's own storage, but the write lands on another field, which it does not reach.
//~ OUTCOME value 6
effect E { tail op go() -> Int; }
handler H(x: Int, mut n: Int) for E shared {
    tail go() {
        let p = &self.x;
        self.n = 5;
        *p +% self.n
    }
}
fn main() -> Int { with h = H(1, 0) { h.go() } }
