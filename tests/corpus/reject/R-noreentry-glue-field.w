// corpus.md §5.L.5 R-noreentry-glue-field ❌ R-NoReentry: R-noreentry-glue-same-instance with the glue run as a field's, inside the destruction of the struct holding it
// The destruction of `E` runs `D`'s glue with the capabilities its supply gives (R-DropRow clause 15), and judges its pair there (decision 9930).
//~ ERROR R-NoReentry @13
//~ UNCHECKED violation receiver-loan
effect EH { tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; }
handler HH(mut n: Int) for EH {
    tail run(f: fn() -> Unit) { self.n = 1; f(); self.n = self.n +% 1 }
    tail ping() { self.n = self.n +% 10 }
}
struct D: destruct { x: Int } drop[h: EH, g: EH] { h.run(|| -> Unit { g.ping() }) }
struct E: destruct { d: D }
fn main() -> Unit {
    with h = HH(0) { let e = E { d: D { x: 1 } }; destroy[h, h] e }
}
