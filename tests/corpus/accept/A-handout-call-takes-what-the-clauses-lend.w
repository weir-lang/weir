// corpus.md §5.P.1 A-handout-call-takes-what-the-clauses-lend ✅ R-HandOut: a function hands back what its capability answered; the caller supplies an instance whose clauses lend what its field borrows, never its state, so the answer outlives the `with` (clause 3, decision 17136; value 5)
//~ OUTCOME value 5
effect Rd { tail op peek() -> &Int; }
handler H(r: &Int) for Rd { tail peek() { self.r } }
fn get[c: Rd]() -> &Int { c.peek() }
fn main() -> Int {
    let x = 5;
    let y = 1;
    let q = &y;
    with h = H(&x) { q = get[h](); 0 };
    *q
}
