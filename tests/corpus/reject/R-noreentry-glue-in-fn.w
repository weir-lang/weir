// corpus.md §5.L.5 R-noreentry-glue-in-fn ❌ R-NoReentry: a function destroys a struct whose glue hands `h.run` a closure performing on `g`, with its own parameters, and `main` supplies for `g` a handler over `h`
// The destruction in `k` cannot tell its parameters apart and records the pair for `k`'s caller (R-NoReentry clause 7, decision 9930).
//~ ERROR R-NoReentry @16
//~ UNCHECKED violation receiver-loan
effect EH { tail op run(f: fn() -> Unit) -> Unit; tail op ping() -> Unit; }
handler HH(mut n: Int) for EH {
    tail run(f: fn() -> Unit) { self.n = 1; f(); self.n = self.n +% 1 }
    tail ping() { self.n = self.n +% 10 }
}
effect EG { tail op ping() -> Unit; }
handler GG(mut n: Int) for EG { tail ping() { self.n = self.n +% 1 } }
handler FwG[h: EH] for EG { tail ping() { h.ping() } }
struct D: destruct { x: Int } drop[h: EH, g: EG] { h.run(|| -> Unit { g.ping() }) }
fn k[h: EH, g: EG]() -> Unit { let d = D { x: 1 }; destroy[h, g] d }
fn main() -> Unit {
    with h = HH(0) { with g = FwG[h] { k[h, g]() } }
}
