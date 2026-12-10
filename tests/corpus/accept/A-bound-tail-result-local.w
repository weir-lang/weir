// corpus.md §5.P.1 A-bound-tail-result-local ✅ One check of `get` serves `handler F(r: &Int) for Rd { tail peek() { self.r } }` and `handler T(n: Int) for Rd { tail peek() { &self.n } }`

// Each result is read inside its `with` (`with h = F(&x) { let p = get[h](); *p }`), while `x` and the state are alive. Value 12.
//~ OUTCOME value 12
effect Rd { tail op peek() -> &Int; }
handler F(r: &Int) for Rd { tail peek() { self.r } }
handler T(n: Int) for Rd { tail peek() { &self.n } }
fn get[c: Rd]() -> &Int { c.peek() }
fn main() -> Int {
    let x = 5;
    let a = with h = F(&x) { let p = get[h](); *p };
    let b = with t = T(7) { let p = get[t](); *p };
    a +% b
}
