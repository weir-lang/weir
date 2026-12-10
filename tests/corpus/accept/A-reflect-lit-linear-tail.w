// corpus.md §5.W.17 A-reflect-lit-linear-tail ✅ W-FieldLoop, R-Edge: a reflected literal of linear fields whose expressions cannot abort strands nothing

// `T: linear reflect struct(Make)` makes the field binder linear too (W-FieldLoop clause 2): the fields the literal has evaluated have no destructor and stay pending (R-Edge clause 2). `make` is `tail`, so no field's expression has an A edge, and nothing linear is stranded; `main` consumes the `L` with `discard`. Value 0.
// --- shared setup ---
effect Make<Self_: linear> { tail op make() -> Self_; }
struct M: linear { n: Int }
handler MakeM for Make<M> { tail make() { M { n: 0 } } }
canon Make<M> = MakeM;
handler DeriveMake<T: linear reflect struct(Make)> for Make<T> {
    tail make() { T { [f]: with h = canon Make<f> { h.make() } } }
}
struct L: linear { m: M, k: M }
canon Make<L> = DeriveMake<L>;
// --- case ---
//~ OUTCOME value 0
fn main() -> Int {
    let l = with h = canon Make<L> { h.make() };
    discard l;
    0
}
