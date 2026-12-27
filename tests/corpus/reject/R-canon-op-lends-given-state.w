// corpus.md §5.K.207 R-canon-op-lends-given-state ❌ R-Loan: a canonical handler's op returns a borrow of the state of the capability it was given, and `g` is performed again while that is held
// A `canon` installation lends what its clause is given lends, as one of the handler by name does (R-HandOut clause 5, decision 16633).
//~ ERROR R-Loan @14
//~ UNCHECKED violation receiver-loan
effect In { tail op peek() -> &Int; }
handler I(n: Int) for In { tail peek() { &self.n } }
effect Get<S> { tail op get(s: &S) -> &Int row {In}; }
handler GetInt[c: In] for Get<Int> { tail get(s: &Int) { c.peek() } }
canon Get<Int> = GetInt;
fn main() -> Int {
    let z = 0;
    with c = I(5) { with g = canon Get<Int>[c] {
        let r = g.get(&z);
        let q = g.get(&z);
        *r +% *q
    } }
}
