// corpus.md §5.L.5 R-noreentry-via-inst ❌ R-NoReentry

// The closure handed to `c.run` performs on `p = Poker[c]`, whose clause runs `c.run` (receiver-loan monitor). The closure handed to `c.run` performs on `p`, whose clause runs `c.run`: `c` is re-entered through `p`'s Δ_inst.
//~ ERROR R-NoReentry @11
//~ UNCHECKED violation receiver-loan
effect Run { tail op run(f: fn() -> Unit) -> Unit; }
handler Runner(tag: Int) for Run { tail run(f: fn() -> Unit) { f() } }
effect Poke { tail op poke() -> Unit; }
handler Poker[r: Run](tag: Int) for Poke { tail poke() { r.run(|| -> Unit { event("inner") }) } }
fn main() -> Unit {
    with c = Runner(0) { with p = Poker[c](0) { c.run(|| -> Unit { p.poke() }) } }
}
//| with c = Runner { with p = Poker[c] { c.run(|| -> Unit { p.poke() }) } }
