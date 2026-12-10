// corpus.md §5.D.1 R-op-origin-decl-resume-match-join ❌ R-HandOut
// Both arms of a `match` are the clause's own continuation, so the joined value still declares `{x}`: `resume k2(&self.n)` is rejected at the `resume` (object-liveness monitor).
//~ ERROR R-HandOut @8
//~ UNCHECKED violation object-liveness
enum Sel: destruct { Yes, No }
effect Pick { once op pick(x: &Int) -> &{x} Int; }
handler H(n: Int) for Pick {
    once pick(x: &Int) cont k { let s = Yes; let k2 = match s { Yes => k, No => k }; resume k2(&self.n) }
}
fn main() -> Int { let v = 5; let r = with h = H(9) { h.pick(&v) }; *r }
