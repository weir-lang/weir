// corpus.md §5.K.56 R-ambient-generic-destroy-via-helper ❌ R-Residual: `realtime` code calls a helper that hands a struct whose glue calls an extern to a generic destroy, and another that names that struct but only calls a non-generic destroy (decision 680)
// A unit calling a generic unit that destroys values of its type parameters destroys too, so its call-graph edges reach the glue of the structs it names (R-NoAmbient clause 2): `hand` reaches `Noisy`'s glue through `consume<Noisy>`, and `rt2` reads `foreign` from it. A call of a non-generic destroy is no such call: `look` names `Noisy` and calls `own`, which destroys only its own `L`, so `look` reaches no glue and `rt` is accepted. Unchecked, `effect-row` fires where `rt2` reaches the glue's extern call (`foreign`). (kills `replace has_types -> bool with false`, `replace has_types -> bool with true`)
//~ ERROR R-Residual @13
//~ UNCHECKED violation effect-row
extern "C" fn log_c(n: Int) -> Int { n }
struct Noisy: destruct { n: Int } drop { log_c(self.n); () }
struct L: destruct { n: Int } drop { () }
fn own() -> Int { let l = L { n: 1 }; destroy l; 1 }
fn consume<T>(x: T) -> Unit { destroy x }
fn look(x: &Noisy) -> Int { own() }
fn hand() -> Int { consume<Noisy>(Noisy { n: 2 }); 1 }
fn rt(x: &Noisy) -> Int within realtime { look(x) }
fn rt2() -> Int within realtime { hand() }
fn main() -> Int { let c = Noisy { n: 1 }; let r = rt(&c); destroy c; r +% rt2() }
