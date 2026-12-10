// corpus.md §5.J A-alias-included-op ✅ a `Top` handler, `effect Top : Base`, served as a `Base` capability to a function within `{ Base }` and as a `Top` one to a function within `{ Top }`, performs `Base`'s `tick` in each
// The `effect-row` monitor charges an op the effect declaring it, `Base` for `tick`, and an alias admits it when it names an effect between that one and the instance's, as the parameter the instance served may be (W-Cap clause 7, R-Residual). Until decision 5090 it charged the instance's effect, `Top`, and fired in `lo` on this accepted program; `hi` is the neighbour where only the effect between, `Top`, is named (`Base` has a `once` op, so R-Residual clause 5 does not admit it).
//~ OUTCOME value ()
//~ TRACE tick, tick, top
effect Base { once op hop() -> Unit; tail op tick() -> Unit; }
effect Top : Base { tail op top() -> Unit; }
handler T for Top {
    once hop() cont k { resume k(()) }
    tail tick() { event("tick") }
    tail top() { event("top") }
}
limit small = names only {Base} ground {};
limit big = names only {Top} ground {};
fn lo[b: Base]() -> Unit within small { b.tick() }
fn hi[t: Top]() -> Unit within big { t.tick(); t.top() }
fn main() -> Unit {
    with t = T { lo[t](); hi[t]() }
}
