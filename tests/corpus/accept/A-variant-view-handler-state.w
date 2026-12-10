// corpus.md §5.K.34 A-variant-view-handler-state ✅ R-Loan, W-FieldLoop: a variant view of handler state taken in a clause is a borrow of this entry of the clause
// `match &self.s { [v](p) => … }` binds `p` to the payload of the state's variant; the view is a borrow of `Hold`'s state taken in this clause entry, so reading through it passes the receiver-loan monitor (R-Loan). Value 1. (kills `src/interp.rs:4036:13: delete match arm Root::Inst(i) in M<'a, 'p, 't>::variant_match`: with epoch 0 the view counts as taken before the entry, and the monitor fires)
//~ OUTCOME value 1
enum E: forget copy { A(Int), B(Int) }
effect Get { tail op get() -> Int; }
handler Hold(s: E) for Get {
    tail get() {
        let n = 0;
        comptime for v in variants<E>() {
            match &self.s {
                [v](p) => { comptime for f in v.fields() { let r = &p.[f]; n = n +% 1 } },
                _ => (),
            }
        };
        n
    }
}
fn main() -> Int { with h = Hold(B(7)) { h.get() } }
