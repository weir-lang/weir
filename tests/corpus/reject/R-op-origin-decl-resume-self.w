// corpus.md §5.D.1 R-op-origin-decl-resume-self ❌ R-HandOut
// An op `once op pick(x: &Int) -> &{x} Int` declares that its result borrows only from `x`, so a clause that resumes its continuation with `&self.n` is rejected at the `resume`, and the caller's borrow outliving the `with` would otherwise dangle (object-liveness monitor).
//~ ERROR R-HandOut @7
//~ UNCHECKED violation object-liveness
effect Pick { once op pick(x: &Int) -> &{x} Int; }
handler H(n: Int) for Pick {
    once pick(x: &Int) cont k { resume k(&self.n) }
}
fn main() -> Int {
    let v = 5;
    let r = with h = H(9) { h.pick(&v) };
    *r
}
