// corpus.md §5.K.144 A-reflect-match-handler-state ✅ R-Loan, W-FieldLoop: a `comptime match` view of handler state taken in a clause is a borrow of this entry of the clause
// `comptime match &self.s { [v](p) => p.b }` binds `p` to a borrow of `Hold`'s state taken in this clause entry, so reading through it passes the receiver-loan monitor (R-Loan); A-variant-view-handler-state's `comptime match` twin. Value 7. (kills `src/interp.rs:4456:13: delete match arm Root::Inst(i) in M::reflect_match`: with epoch 0 the borrow counts as taken before the entry, and the monitor fires)
//~ OUTCOME value 7
struct P: forget copy { a: Int, b: Int }
effect Get { tail op get() -> Int; }
handler Hold(s: P) for Get {
    tail get() {
        comptime match &self.s {
            [v](p) => p.b,
        }
    }
}
fn main() -> Int { with h = Hold(P { a: 1, b: 7 }) { h.get() } }
