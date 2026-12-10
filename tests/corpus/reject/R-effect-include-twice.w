// corpus.md §5.A R-effect-include-twice ❌ W-Name: `effect Host : Clock + Clock` names one parent twice, which includes nothing more: the second is W-Name
// Decision 4177. A parent an earlier one already includes (`Logged : Host + Base` in A-effect-include-two-parents) brings no ops and is admitted, as Rust admits a redundant supertrait; naming the same effect twice is a slip, as a parameter declared twice is.
//~ ERROR W-Name @6
// --- shared setup ---
effect Clock { tail op now() -> Int; }
effect Host : Clock + Clock { tail op log() -> Unit; }
fn main() -> Int { 0 }
//| effect Host : Clock + Clock { fn log(); }
