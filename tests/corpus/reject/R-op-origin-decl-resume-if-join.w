// corpus.md §5.D.1 R-op-origin-decl-resume-if-join ❌ R-HandOut
// Both arms of an `if` are the clause's own continuation, so the joined value still declares `{x}`: `resume k2(&self.n)` is rejected at the `resume` (object-liveness monitor).
//~ ERROR R-HandOut @7
//~ UNCHECKED violation object-liveness
effect Pick { once op pick(x: &Int) -> &{x} Int; }
handler H(n: Int) for Pick {
    once pick(x: &Int) cont k { let k2 = if self.n > 0 { k } else { k }; resume k2(&self.n) }
}
fn main() -> Int { let v = 5; let r = with h = H(9) { h.pick(&v) }; *r }
