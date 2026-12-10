// corpus.md §5.K.4 A-user-op-retire-no-diverge ✅ R-Residual A user op named `retire` runs no drop glue, so a call that performs it does not diverge (R-Residual)

// The op's name gives it no destruction: `Keep`'s clause destroys nothing, so `Spinny`'s looping glue is not reached, and `twice` fits `calm` (value 14).
//~ OUTCOME value 14
effect Archive { tail op retire(x: Int) -> Unit; }
limit calm = names only {Archive} ground {};
handler Keep for Archive { tail retire(x: Int) { () } }
struct Spinny: destruct {} drop { loop {} }
fn file[a: Archive](x: Int) -> Int { a.retire(x); x }
fn twice[a: Archive](x: Int) -> Int within calm { file[a](x) +% file[a](x) }
fn main() -> Int { with a = Keep { twice[a](7) } }
