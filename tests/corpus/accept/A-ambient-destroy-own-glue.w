// corpus.md §5.G A-ambient-destroy-own-glue ✅ R-Residual: a `realtime` function calls a helper that destroys only its own struct, and instantiates a generic destroy with it, while another struct's glue calls an extern (decision 680)
// A destroy runs the glue of the types its code names, and a generic one the glue of what its instance is given (R-NoAmbient clause 2): `own` names `L` alone, so the call reaches neither `Noisy`'s glue nor the prelude's, and `consume<L>` charges `L`'s glue at `rt`. Before decision 680 every destroy reached every glue in the program, and `rt` was R-Residual on both lines for `foreign` and `diverge`. Value 2, trace `noisy`.
//~ OUTCOME value 2
//~ TRACE noisy
extern "C" fn log_c(n: Int) -> Int { n }
struct Noisy: destruct { n: Int } drop { event("noisy"); log_c(self.n); () }
struct L: destruct { n: Int } drop { () }
fn own() -> Int { let l = L { n: 1 }; destroy l; 1 }
fn consume<T>(x: T) -> Unit { destroy x }
fn rt() -> Int within realtime { consume<L>(L { n: 2 }); own() }
fn main() -> Int { let c = Noisy { n: 1 }; destroy c; rt() +% 1 }
//| extern "C" fn log_c(n: Int) -> Int { n }
//| struct Noisy: destruct { n: Int } drop { event("noisy"); log_c(self.n); () }
//| struct L: destruct { n: Int } drop { () }
//| fn own() -> Int { let l = L { n: 1 }; 1 }
//| fn consume<T>(x: T) { }
//| fn rt() -> Int within realtime { consume(L { n: 2 }); own() }
//| fn main() -> Int { let c = Noisy { n: 1 }; rt() + 1 }
