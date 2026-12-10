// corpus.md §5.S.2 A-frozen-state-op-results-mut-of-mut-written ✅ value 1: `p = h.peek()` (`&self.m`) read, then `q = h.pm()` (`&mut self.m`, an `&mut &mut Int`) taken and `**q = 5` written
// Only a result of a type lending shared reborrows past the state it borrows as a shared one (`state_behind`, decision 7354): `q`, an `&mut` borrow of the state, lends exclusively, so it takes no shared loan of `x` that the write through itself would end. Taking that loan for it refused this program (mutation survivors `loans.rs:894:30` and `894:56`, decision 7383; op-result matrix row `main-mut-peek-pm-PRWX`). The unchecked run is quiet.
//~ OUTCOME value 1
effect Rd {
    tail op peek() -> &&mut Int;
    tail op pm() -> &mut &mut Int;
}
handler S(mut m: &mut Int) for Rd {
    tail peek() { &self.m }
    tail pm() { &mut self.m }
}
fn main() -> Int {
    let x = 1;
    with h = S(&mut x) {
        let p = h.peek();
        let v = **p;
        let q = h.pm();
        **q = 5;
        v
    }
}
