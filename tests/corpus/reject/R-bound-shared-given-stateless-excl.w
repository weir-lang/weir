// corpus.md §5.K.202 R-bound-shared-given-stateless-excl ❌ R-Bound: a `shared` handler given a stateless exclusive token does not meet a `shared` bound
// (kills `src/check/eff.rs:128:41: replace && with || in CapSig::shared_portable`, `src/check/eff.rs:128:66: replace && with || in CapSig::shared_portable`; decision 6192) `Plain` has no fields, so its token is portable (R-ShareCap clause 1), but its receiver is exclusive: `Fwd`, `shared` and given it, is not what a `shared` bound admits (R-Loan *Mode* clause 4, `inst_shared`). Static only.
//~ ERROR R-Bound @9
// --- shared setup ---
effect Log { tail op log(x: Int) -> Unit; }
handler Plain for Log { tail log(x: Int) { () } }
handler Fwd[l: Log] for Log shared { tail log(x: Int) { l.log(x) } }
fn go[l: Log shared]() -> Unit { l.log(1) }
fn main() -> Int { with p = Plain { with h = Fwd[p] { go[h]() } }; 1 }
