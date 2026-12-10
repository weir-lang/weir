// corpus.md §5.K.203 A-within-included-op-declaring-effect ✅ R-Residual: a `Top` capability's `tick`, declared by `Base`, inside `within` a limit naming only `Base`
// (kills `src/check/calls.rs:4598:28: replace match guard d != info.sig.effect with false in Checker<'p>::op_eff`; decision 6235) The op is charged as the effect declaring it (W-Cap clause 9), `Base`, which `small` names: A-alias-included-op's `lo` through a block limit, the capability served as its own `Top`. The mutant charged the capability's effect, `Top`, outside `small`: R-Residual. Trace `tick`.
//~ OUTCOME value ()
//~ TRACE tick
// --- shared setup ---
effect Base { once op hop() -> Unit; tail op tick() -> Unit; }
effect Top : Base { tail op top() -> Unit; }
handler T for Top {
    once hop() cont k { resume k(()) }
    tail tick() { event("tick") }
    tail top() { event("top") }
}
limit small = names only {Base} ground {};
fn main() -> Unit {
    with t = T { within small { t.tick() } }
}
