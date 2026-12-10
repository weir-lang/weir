// corpus.md §5.D.1 R-op-origin-decl-resume-let-copy ❌ R-HandOut
// `let k2 = k` is the same continuation, not a new one: the copy keeps the declared origin check, so `resume k2(&self.n)` in a clause whose op declares `-> &{x} Int` is rejected at the `resume` (object-liveness monitor).
//~ ERROR R-HandOut @7
//~ UNCHECKED violation object-liveness
effect Pick { once op pick(x: &Int) -> &{x} Int; }
handler H(n: Int) for Pick {
    once pick(x: &Int) cont k { let k2 = k; resume k2(&self.n) }
}
fn main() -> Int { let v = 5; let r = with h = H(9) { h.pick(&v) }; *r }
