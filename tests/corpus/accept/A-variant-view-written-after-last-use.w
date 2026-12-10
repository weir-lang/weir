// corpus.md §5.W.17 A-variant-view-written-after-last-use ✅ R-Loan: a write to handler state after a variant view's last use ends a loan nothing reads again
// R-variant-view-state-written-before-use with the write after the field loop: `p` holds the loan `&self.s` (decision 11010) only to its last use, `&p.[f]`, as a plain payload binder does, so `self.s = A(3)` after the loop ends nothing a later use reads. The view counts `B(7)`'s one field, then the state reads `A(3)`. Value 1 + 3 = 4.
//~ OUTCOME value 4
enum E: forget copy { A(Int), B(Int) }
effect Get { tail op get() -> Int; }
handler Hold(mut s: E) for Get {
    tail get() {
        let n = 0;
        comptime for v in variants<E>() {
            match &self.s {
                [v](p) => {
                    comptime for f in v.fields() { let r = &p.[f]; n = n +% 1 };
                    self.s = A(3)
                },
                _ => (),
            }
        };
        match self.s { A(k) => n +% k, B(k) => n }
    }
}
fn main() -> Int { with h = Hold(B(7)) { h.get() } }
