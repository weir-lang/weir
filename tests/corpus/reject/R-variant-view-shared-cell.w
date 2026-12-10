// corpus.md §5.W.17 R-variant-view-shared-cell ❌ R-SharedState: a variant view borrows a `mut` field of a `shared` clause's state, a cell, as `match &self.s` does
// `match &self.s { [v] => … }` is a by-borrow `match` of `self.s` (W-FieldLoop clause 6), and in a clause of a `shared` handler no borrow is taken of a `mut` field (R-SharedState clause 8), whether a payload binder or view binds it or not: the view now owes what `match &self.s { A(_) => … }` owes (decision 11010). Static only: with no binder the view holds nothing.
//~ ERROR R-SharedState @10
enum E: forget copy { A(Int), B(Int) }
effect Get { tail op get() -> Int; }
handler Hold(mut s: E) for Get shared {
    tail get() {
        let n = 0;
        comptime for v in variants<E>() {
            match &self.s {
                [v] => n = n +% 1,
                _ => (),
            }
        };
        n
    }
}
fn main() -> Int { with h = Hold(B(7)) { h.get() } }
