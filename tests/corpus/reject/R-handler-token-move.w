// corpus.md §5.D R-handler-token-move ❌ R-NoMove
// A `fix` handler's token cannot be moved to another local. Vehicle (round r13000): the `fix` handler was `Nursery`; any `fix` handler shows it.
//~ ERROR R-NoMove @7
//~ UNCHECKED ill-formed
effect E { tail op e() -> Unit; }
handler K for E fix { tail e() { () } }
fn main() -> Unit { with n = K { let m = n; () } }
//| with n = k() { let m = n; }   // `K` is a `fix` handler
