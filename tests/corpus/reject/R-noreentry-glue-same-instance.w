// corpus.md §5.L.5 R-noreentry-glue-same-instance ❌ R-NoReentry: drop glue hands `h.run` a closure performing on `g`, and the `destroy` supplies one instance for both
// Hole 9930 (found by spike: stream HuntAlias, round r9800). The glue records `g ↦ h` over its `drop[caps]` (R-NoReentry clause 6); its destruction is the caller that judges the record against the capabilities R-DropRow clause 15 gives it, as a call judges a function's (clause 7).
//~ ERROR R-NoReentry @12
//~ UNCHECKED violation receiver-loan
effect EH { tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; }
handler HH(mut n: Int) for EH {
    tail run(f: fn() -> Unit) { self.n = 1; f(); self.n = self.n +% 1 }
    tail ping() { self.n = self.n +% 10 }
}
struct D: destruct { x: Int } drop[h: EH, g: EH] { h.run(|| -> Unit { g.ping() }) }
fn main() -> Unit {
    with h = HH(0) { let d = D { x: 1 }; destroy[h, h] d }
}
