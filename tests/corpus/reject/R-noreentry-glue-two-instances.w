// corpus.md §5.L.5 R-noreentry-glue-two-instances ❌ R-NoReentry: R-noreentry-glue-same-instance with the `destroy` naming two instances of one handler
// Each glue parameter takes the first capability of its effect in the supply (R-DropRow clause 15): `h` and `g` both run on the instance `h`, so the pair `g ↦ h` is one instance at every destruction (decision 9930).
//~ ERROR R-NoReentry @12
//~ UNCHECKED violation receiver-loan
effect EH { tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; }
handler HH(mut n: Int) for EH {
    tail run(f: fn() -> Unit) { self.n = 1; f(); self.n = self.n +% 1 }
    tail ping() { self.n = self.n +% 10 }
}
struct D: destruct { x: Int } drop[h: EH, g: EH] { h.run(|| -> Unit { g.ping() }) }
fn main() -> Unit {
    with h = HH(0) { with g = HH(0) { let d = D { x: 1 }; destroy[h, g] d } }
}
