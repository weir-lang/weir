// corpus.md §5.S.2 A-frozen-state-op-results-field-written-beside ✅ value 1: an instance's state holds `&mut s.a`; `p = h.peek()` (`&self.m`) is live while `s.b`, beside the field it reborrows, is written, then `**p` read
// A shared result borrowing only an instance's state reborrows where the `&mut` that state holds points, `s.a`, at that loan's own path (`result_loan`, decision 7354), so a write of the sibling field `s.b` meets nothing it holds. A loan of `s` at an unknown path refused this program (mutation survivor `loans.rs:788:13`, decision 7383). The unchecked run is quiet.
//~ OUTCOME value 1
struct Pt: forget { a: Int, b: Int }
effect Rd {
    tail op peek() -> &&mut Int;
}
handler S(mut m: &mut Int) for Rd {
    tail peek() { &self.m }
}
fn main() -> Int {
    let s = Pt { a: 1, b: 2 };
    with h = S(&mut s.a) {
        let p = h.peek();
        s.b = 5;
        **p
    }
}
