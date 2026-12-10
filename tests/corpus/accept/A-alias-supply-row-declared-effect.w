// corpus.md §5.J A-alias-supply-row-declared-effect ✅ a handler whose clause performs on a program-declared `Tick` capability is supplied to a `realtime` function
// The instance's clause row `{Tick}` names an effect the program declares with no S edge, which R-Residual clause 5 admits wherever `realtime` limits code, a supplied clause row included (R-BoundSupply clause 1; decision 5060: rejected before). Value 1.
//~ OUTCOME value 1
effect Tick { tail op tick() -> Int; }
effect Bump { tail op bump() -> Int; }
handler T for Tick { tail tick() { 1 } }
handler K[t: Tick] for Bump { tail bump() { t.tick() } }
fn g[b: Bump]() -> Int within realtime { b.bump() }
fn main() -> Int {
    with t = T { with k = K[t] { g[k]() } }
}
