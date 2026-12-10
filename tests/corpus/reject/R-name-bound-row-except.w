// corpus.md §5.J R-name-bound-row-except ❌ W-Name: a capability bound's row wildcard excepts an effect no item declares
// A row wildcard's `names except {…}` is a limit's names list, held to W-Name as `limit`'s are (core.md R-Bound clause 5; decision 5780): `Nope` names nothing, so the wildcard would except nothing it means to.
//~ ERROR W-Name @5
effect Log { tail op log(x: Int) -> Unit; }
fn note[l: Log row {names except {Nope}}](x: Int) -> Unit { l.log(x) }
handler Quiet for Log { tail log(x: Int) { () } }
fn main() -> Int { with l = Quiet { note[l](1) }; 0 }
