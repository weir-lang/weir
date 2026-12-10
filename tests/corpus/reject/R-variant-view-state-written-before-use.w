// corpus.md §5.W.17 R-variant-view-state-written-before-use ❌ R-Loan: a variant view of handler state holds the view's loan, which a write to the state ends before `&p.[f]` reads through the view (hole, found by mutation)
// `match &self.s { [v](p) => … }` borrows `self.s` as `match &self.s { B(p) => … }` does (R-Loan clause 14, W-FieldLoop clause 6): `p` holds the shared loan `&self.s`, which `self.s = B(7)` ends, so `&p.[f]` after the write is R-Loan. Before decision 11010 the view took no loan, and the program was accepted (the fixed mutation set, `WEIR_MUT_SEED=1` mutant 15039 of A-variant-view-handler-state, `mut-flip > write-insert`). Unchecked, frozen-referent reports the read. Neighbours: A-variant-view-handler-state, A-variant-view-written-after-last-use.
//~ ERROR R-Loan @14
//~ UNCHECKED violation frozen-referent
enum E: forget copy { A(Int), B(Int) }
effect Get { tail op get() -> Int; }
handler Hold(mut s: E) for Get {
    tail get() {
        let n = 0;
        comptime for v in variants<E>() {
            match &self.s {
                [v](p) => comptime for f in v.fields() {
                    self.s = B(7);
                    let r = &p.[f];
                    n = n +% 1
                },
                _ => (),
            }
        };
        n
    }
}
fn main() -> Int { with h = Hold(B(7)) { h.get() } }
